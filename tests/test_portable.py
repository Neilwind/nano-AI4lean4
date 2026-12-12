"""Regression checks for discovery, packaging policy and project-local paths."""

from pathlib import Path
import io
import os
import unittest
from unittest.mock import patch

import nano
from scripts import portable
from src import runtime


class PortableChecks(unittest.TestCase):
    def test_release_metadata(self):
        stream = io.BytesIO()
        with portable.archive(stream, "w") as archive:
            archive.write(runtime.ROOT / "lean-toolchain", "app/lean-toolchain")
            archive.writestr("使用说明.txt", "NanoLean")
        with portable.zipfile.ZipFile(stream) as archive:
            for member in archive.infolist():
                self.assertEqual(member.date_time, (1980, 1, 1, 0, 0, 0))
                self.assertEqual(member.extra, b"")
            self.assertEqual(archive.read("使用说明.txt").decode(), "NanoLean")

    def test_publishing_rejects_embedded_home(self):
        with patch.object(portable, "toolchain", return_value=runtime.ROOT / "bin/lean.exe"):
            for encoding in ("utf8", "utf-16-le"):
                with patch.object(Path, "read_bytes", return_value=str(Path.home()).encode(encoding)):
                    with self.assertRaisesRegex(ValueError, "Local build path"):
                        portable.check_executable(Path("worker.exe"))

    def test_ir_signature_required(self):
        members = {
            portable.LEAN + part
            for part in ("bin/lean.exe", "lib/lean/Init.olean", "lib/lean/Std.olean", "lib/lean/Std.ir")
        }
        with self.assertRaisesRegex(ValueError, "IR signatures"):
            portable.check_payload(members)
        portable.check_payload(members | {portable.LEAN + "lib/lean/Std.ir.sig"})

    def test_no_silent_fallback(self):
        with (
            patch.object(runtime, "PORTABLE", True),
            patch.object(runtime, "ROOT", runtime.ROOT / "tests"),
            patch.dict(os.environ, {"NANO_LEAN": str(runtime.NATIVE)}),
        ):
            with self.assertRaisesRegex(RuntimeError, "缺少便携版 Lean"):
                runtime.toolchain()

    def test_relative_io(self):
        package = runtime.ROOT / "dist/NanoLean"
        with (
            patch.object(nano, "PROJECT", package),
            patch.object(nano, "ROOT", package / "app"),
            patch.object(nano, "PORTABLE", True),
        ):
            self.assertEqual(nano.project_file("examples/mod.txt"), package / "examples/mod.txt")
            for name in (".", "../outside.txt", "app/nano.py", "outputs/../../test.lean"):
                with self.assertRaises(ValueError):
                    nano.project_file(name)

    def test_allowlisted_release_files(self):
        # The runtime is separately verified against the upstream archive at build time.
        for kind in ("std", "full"):
            items = dict((target, p) for p, target in portable.app_files(kind))
            for required in (
                "app/src/engine.py",
                "app/build/Worker.exe",
                "app/models/policy.json",
                "app/src/diagnostics.py",
                "app/gui.py",
                "app/nano.py",
                "nano.cmd",
                "NanoLean.exe",
                "环境自检.cmd",
                "examples/mod.txt",
            ):
                self.assertIn(required, items)
            self.assertEqual("examples/linear.txt" in items, kind == "full")
            for name in items:
                self.assertFalse(
                    set(Path(name).parts) & {"outputs", "data", "__pycache__", ".tmp", ".git", "reports"}
                )
                self.assertNotIn("..", Path(name).parts)

    def test_deployment_uses_prebuilt_checker_even_after_unzip(self):
        checker = runtime.Checker()
        with (
            patch.object(runtime, "PORTABLE", True),
            patch.object(runtime, "NATIVE", runtime.ROOT / "nano.py"),
            patch.object(runtime, "toolchain", return_value=runtime.ROOT / "runtime/lean/bin/lean.exe"),
            patch.object(runtime.subprocess, "Popen", side_effect=OSError("probe")) as spawn,
        ):
            with self.assertRaisesRegex(OSError, "probe"):
                checker.start()
            self.assertEqual(spawn.call_args.args[0][0], runtime.ROOT / "nano.py")
            self.assertEqual(spawn.call_args.kwargs["creationflags"], runtime.NO_WINDOW)
