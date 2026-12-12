"""Call an extracted NanoLean package from another Python application."""

import json
from pathlib import Path
import subprocess


def prove(home, statement, *, timeout=2, mathlib=False):
    """Use a trusted local package. Send only the Lean statement on standard input."""
    home = Path(home).resolve()
    app = home / "app"
    if not (app / "portable.json").is_file():
        raise FileNotFoundError(f"请将 home 指向完整解压后的 NanoLean.exe 所在目录。当前目录为 {home}")
    command = [
        app / "runtime/python/python.exe",
        "-E", "-s", "-B", "-X", "utf8",
        app / "nano.py", "prove", "--warm", "--timeout", str(timeout), "--json",
    ]
    if mathlib:
        command.append("--mathlib")
    proc = subprocess.run(
        command, cwd=home, input=statement, encoding="utf-8", capture_output=True
    )
    if proc.returncode not in (0, 1) or not proc.stdout.strip():
        raise RuntimeError(proc.stderr.strip() or f"NanoLean exited with code {proc.returncode}")
    return json.loads(proc.stdout)


if __name__ == "__main__":
    directory = Path(__file__).resolve().parents[1] / "dist" / "NanoLean"
    result = prove(directory, "∀ n : Nat, n ≤ n + 2")
    print(result["code"] if result["passed"] else result["status"])
