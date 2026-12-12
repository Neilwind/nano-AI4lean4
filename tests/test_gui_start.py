"""Startup and hand-off tests. No desktop, subprocess or network required."""

import json
from pathlib import Path
from queue import Queue
import tempfile
import unittest
from unittest.mock import Mock

try:
    import gui
except ImportError as exc:
    if exc.name not in {"tkinter", "_tkinter"}:
        raise
    gui = None


@unittest.skipIf(gui is None, "Tk not installed")
class FirstRun(unittest.TestCase):
    def setUp(self):
        app = self.app = gui.ProofWindow.__new__(gui.ProofWindow)
        app.phase, app.mode = "init", "Std"
        app.pending = app.loading_mode = None
        app.has_mathlib = True
        app.jobs, app.events = Queue(), Queue()
        for name in ("root", "input", "seconds", "generate", "output", "connection",
                     "status", "detail", "metrics", "copy"):
            setattr(app, name, Mock())
        app.modes = {"Std": Mock(), "Mathlib": Mock()}
        app.examples = [Mock()]
        app.seconds.get.return_value = "1.75"
        app.input.get.return_value = gui.EXAMPLES[0][1]
        app.start()
        self.assertEqual(app.jobs.get_nowait(), ("start", False))

    def reply(self, kind="ready", data=None):
        self.app.events.put((kind, data))
        self.app.poll()

    def test_only_explicit_request_starts_proof(self):
        app = self.app
        app.load_example(gui.EXAMPLES[-1][1])
        self.assertEqual(app.mode, "Mathlib")
        self.reply()
        self.assertEqual(app.jobs.get_nowait(), ("start", True))
        self.reply()
        self.assertEqual(app.phase, "ready")
        self.assertTrue(app.jobs.empty())
        app.load_example(gui.EXAMPLES[0][1])
        self.assertEqual(app.jobs.get_nowait(), ("start", False))

    def test_submit_before_first_import_and_cancel(self):
        app = self.app
        app.submit()
        self.assertEqual(app.phase, "queued")
        app.activate()
        self.reply()
        self.assertEqual(app.phase, "ready")
        self.assertTrue(app.jobs.empty())
        app.submit()
        self.assertEqual(app.jobs.get_nowait(), ("prove", gui.EXAMPLES[0][1], 1.75))
        self.reply("result", {"status": "proved", "code": "proof"})
        app.copy_code()
        app.root.clipboard_append.assert_called_once_with("proof")

    def test_real_input_while_std_warms_hands_off_once(self):
        app = self.app
        s = "∀ x : ℝ, x = x"
        app.input.get.return_value = s
        app.changed(None)
        self.assertEqual(app.mode, "Mathlib")
        app.submit()
        app.submit()
        self.reply()
        self.assertEqual(app.jobs.get_nowait(), ("start", True))
        self.assertTrue(app.jobs.empty())
        self.reply()
        self.assertEqual(app.jobs.get_nowait(), ("prove", s, 1.75))
        self.assertTrue(app.jobs.empty())

    def test_missing_mathlib_keeps_std_available(self):
        app = self.app
        app.has_mathlib = False
        self.reply()
        app.input.get.return_value = "∀ x : Real, x = x"
        app.submit()
        self.assertEqual(app.mode, "Std")
        self.assertIn("完整版", app.output.insert.call_args.args[1])
        self.assertTrue(app.jobs.empty())
        app.input.get.return_value = "1 = 1"
        app.submit()
        self.assertEqual(app.jobs.get_nowait(), ("prove", "1 = 1", 1.75))

    def test_timeout_recovery_cannot_submit_stale_job(self):
        app = self.app
        self.reply()
        app.submit()
        app.jobs.get_nowait()
        self.reply("result", {"status": "timeout"})
        app.submit()
        self.reply("recovery_error", "Lean failed")
        self.assertIsNone(app.pending)
        self.assertEqual(app.phase, "unavailable")
        app.activate()
        self.assertEqual(app.jobs.get_nowait(), ("start", False))
        self.reply()
        self.assertTrue(app.jobs.empty())

    def test_incomplete_manifest(self):
        folder = gui.ROOT / ".tmp"
        folder.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=folder) as tmp:
            root = Path(tmp)
            self.assertFalse(gui.mathlib_available(root))
            (root / "vendor").mkdir()
            (root / "vendor/mathlib.json").write_text(
                json.dumps({"paths": ["first", "second"], "modules": ["Mathlib.Basic"]}),
                encoding="utf-8",
            )
            (root / "first/Mathlib").mkdir(parents=True)
            self.assertFalse(gui.mathlib_available(root))
            (root / "first/Mathlib/Basic.olean").touch()
            self.assertFalse(gui.mathlib_available(root))
            (root / "second").mkdir()
            self.assertTrue(gui.mathlib_available(root))
            (root / "vendor/mathlib.json").write_text("{", encoding="utf-8")
            self.assertFalse(gui.mathlib_available(root))
