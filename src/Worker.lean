module

import Lean
import all Lean.Environment

open Lean

/- Lean 4.36's ordinary (non-module) imports need every transitive olean and IR part.
   Only the independent file reads overlap. Preserve the DFS order of importModulesCore
   and let Lean initialize all extensions on one thread in finalizeImport. -/
private def readDependency (i : Import) : IO ImportedModule := do
  let parts ← readModuleDataPartsOfMod i.module
  let irParts ← readIRPartsOfMod i.module
  return { i with isExported := false, importAll := true, irPhases := .all,
                  parts, irParts, hasData := true, needsIRTrans := true }

private structure Loader where
  state : ImportState := {}
  tasks : Std.HashMap Name (Task (Except IO.Error ImportedModule)) := {}

private partial def visit (imports : Array Import) : StateRefT Loader IO Unit := do
  for i in imports do
    unless (← get).tasks.contains i.module do
      let task ← IO.asTask (readDependency i)
      modify fun s => { s with tasks := s.tasks.insert i.module task }
  for i in imports do
    unless (← get).state.moduleNameMap.contains i.module do
      let some task := (← get).tasks[i.module]?
        | throw (IO.userError s!"missing import task for {i.module}")
      let loaded ← IO.ofExcept task.get
      -- Sibling prefetch may have seen a different edge first.
      let mod := { loaded with isMeta := i.isMeta }
      let some data := mod.mainModule?
        | throw (IO.userError s!"missing data for {i.module}")
      visit data.imports
      modify fun s => { s with state := {
        moduleNames := s.state.moduleNames.push i.module
        moduleNameMap := s.state.moduleNameMap.insert i.module mod
      } }

private def loadBase (imports : Array Import) (opts : Options) : IO Environment := do
  if (← IO.getEnv "NANO_SERIAL_IMPORT") == some "1" then
    return ← importModules imports opts (trustLevel := 0) (leakEnv := true) (loadExts := true)
  let (_, loader) ← (visit imports).run {}
  withImporting do
    finalizeImport loader.state imports opts (trustLevel := 0) (leakEnv := true) (loadExts := true)

private structure Request where
  name : String
  code : String
  deriving FromJson

private def failure (message : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str (message.take 1000).toString)]

/-- Keep at most one failed attempt. Only Lean's own incremental frontend decides
    which completed header or tactic steps may be reused. Never carry forward a
    candidate's environment or its previous verdict as the new starting state. -/
private abbrev Previous := Option (String × Elab.IncrementalState)

private def verify (env : Environment) (opts : Options) (req : Request)
    (last : IO.Ref Previous) : IO Json := do
  let prev ← last.swap none
  let n := req.name.toName
  if env.contains n then return failure "theorem already exists"
  match Parser.runParserCategory env `command req.code with
  | .error msg => return failure msg
  | .ok cmd =>
    unless cmd.isOfKind `Lean.Parser.Command.declaration &&
           cmd[1].isOfKind `Lean.Parser.Command.theorem do
      return failure "expected theorem declaration"
  let header := (req.code.splitOn " := by").head!
  let old := prev.bind fun (key, snapshot) => if key == header then some snapshot else none
  let ctx := Parser.mkInputContext req.code "<local>"
  let inc ← Elab.IO.processCommandsIncrementally ctx {} (Elab.Command.mkState env {} opts) old
  let log := inc.commandState.messages
  if log.hasErrors then
    last.set (some (header, inc))
    -- Python displays the first failure only. Preserve parse errors on every attempt.
    if old.isSome then return failure "tactic failed"
    for msg in log.toList do
      if msg.severity == .error then return failure (← msg.data.toString)
    return failure "Lean error"
  let result := inc.commandState.env
  let some (.thmInfo thm) := result.checked.get.find? n
    | return failure "theorem missing from checked environment"
  if thm.value.hasSorry || thm.type.hasSorry then return failure "sorryAx"
  let (axs, _) ← (collectAxioms (m := CoreM) n).toIO
    { fileName := "<local>", fileMap := default } { env := result }
  unless axs.all (fun ax => #[`propext, `Classical.choice, `Quot.sound].contains ax) do
    return failure s!"unexpected axioms: {axs}"
  return Json.mkObj [("ok", .bool true), ("axioms", toJson (axs.map toString))]

public unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := ({} : Options) |>.setBool `Elab.async false
    |>.setBool `autoImplicit false |>.set `maxHeartbeats (180000 : Nat)
  let mods := if args.isEmpty then ["Init", "Std"] else args
  let env ← loadBase (mods.toArray.map fun s => {module := s.toName}) opts
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let last ← IO.mkRef none
  stdout.putStrLn "READY"
  stdout.flush
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let answer ← try
      match Json.parse line >>= fromJson? with
      | .ok req => verify env opts req last
      | .error msg => pure (failure msg)
    catch e => pure (failure (toString e))
    stdout.putStrLn answer.compress
    stdout.flush
