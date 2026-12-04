"""Score-blind tests for the optimized comparison pair."""
import importlib.util
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch


class TestCorpusE(unittest.TestCase):
    def setUp(self):
        path = (Path(__file__).resolve().parents[1] /
                "research/mdl/corpus-e/run_corpus_e.py")
        spec = importlib.util.spec_from_file_location("e_runner",path)
        self.runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.runner)

    def test_matched_targets_and_one_locality_lemma(self):
        packets,digests=self.runner.packets()
        self.assertEqual(len(set(digests.values())),2)
        for rows in packets.values():
            self.assertEqual(tuple(r.name for r in rows if r.kind=="statement"),
                             self.runner.TARGETS)
            self.assertEqual(sum(r.name=="locality" for r in rows),1)

    def test_freeze_is_required_before_assembly_or_scoring(self):
        with patch.object(self.runner,"git",
                          side_effect=subprocess.CalledProcessError(128,"git")), \
             patch.object(self.runner,"packets") as load:
            with self.assertRaisesRegex(ValueError,"no committed Corpus E freeze"):
                self.runner.run()
            load.assert_not_called()
