from hashlib import sha1
import json
from pathlib import Path
from subprocess import CalledProcessError
import runpy
import tempfile
import unittest
from unittest.mock import patch


class CorpusCReviewGateTests(unittest.TestCase):
    def setUp(self):
        path = Path(__file__).resolve().parents[1] / "research/mdl/corpus-c/run_pilot.py"
        self.check = runpy.run_path(str(path))["load_accepted"]

    def test_refuses_missing_or_unaccepted_preregistration(self):
        with patch.dict(self.check.__globals__, {
                "_git": lambda *args: (_ for _ in ()).throw(CalledProcessError(1, args))}):
            with self.assertRaisesRegex(ValueError, "no preregistration committed"):
                self.check(None)
        with patch.dict(self.check.__globals__, {"_git": lambda *args: '{"status":"draft"}'}):
            with self.assertRaisesRegex(ValueError, "not accepted"):
                self.check(None)

    def test_refuses_review_input_drift(self):
        with tempfile.TemporaryDirectory() as tmp:
            paper = Path(tmp) / "mock.pdf"
            paper.write_bytes(b"fixture")
            blob = sha1(b"blob 7\0fixture").hexdigest()
            def git(*args):
                if args[0] == "show":
                    return json.dumps(dict(status="accepted", source_blob=blob,
                                           review_commit="a"*40))
                if args[0] == "diff":
                    raise CalledProcessError(1, args)
                return ""
            with patch.dict(self.check.__globals__, {"_git": git}):
                with self.assertRaisesRegex(ValueError, "measured inputs/code changed"):
                    self.check(paper)
