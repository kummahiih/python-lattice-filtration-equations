"""Score-blind checks on the v2 overlay and its required release gate."""
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch
import subprocess


class TestFollowup(unittest.TestCase):
    def setUp(self):
        runner = (Path(__file__).resolve().parents[1] /
                  "research/mdl/category-v2/run_followup.py")
        spec = importlib.util.spec_from_file_location("category_followup", runner)
        self.followup = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.followup)

    def test_requires_committed_freeze_before_assembly_or_scoring(self):
        with patch.object(self.followup, "git",
                          side_effect=subprocess.CalledProcessError(128, "git")),              patch.object(self.followup, "load_inputs") as load:
            with self.assertRaisesRegex(ValueError, "no committed v2 freeze"):
                self.followup.measure(Path("unused.pdf"))
            load.assert_not_called()

    def test_exact_replacements_preserve_every_other_record(self):
        inputs, digests, _ = self.followup.load_inputs()
        for corpus, (_, before, after) in inputs.items():
            for lane in ("original", "conventional", "hybrid"):
                self.assertEqual(after[lane], before[lane])
            changes = set()
            for old, new in zip(before["category"], after["category"], strict=True):
                self.assertEqual((old.name, old.kind, old.refs), (new.name, new.kind, new.refs))
                if old.body != new.body:
                    changes.add(old.name)
            self.assertEqual(len(changes), {"A": 11, "B": 13, "C": 17}[corpus])
            self.assertTrue(changes <= self.followup.RULES | self.followup.PROOFS)
            self.assertEqual(len(digests[corpus]), 4)
