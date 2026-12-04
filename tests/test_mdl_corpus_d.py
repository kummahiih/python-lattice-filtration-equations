"""Score-blind gates; no D packet is tokenized by CI."""
import importlib.util
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch


class TestCorpusD(unittest.TestCase):
    def setUp(self):
        path = (Path(__file__).resolve().parents[1] /
                "research/mdl/corpus-d/run_corpus_d.py")
        spec = importlib.util.spec_from_file_location("d_runner",path)
        self.runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.runner)

    def test_packets_share_domain_inputs_claims_and_final_local_answer(self):
        packets, digests = self.runner.packets()
        self.assertEqual(len(set(digests.values())),3)
        for key in ("domain","inputs","coordinate-split","subtraction-kernel",
                    "query-proof",*self.runner.TARGETS):
            rows = [next(r for r in lane if r.name==key) for lane in packets.values()]
            self.assertTrue(all(r==rows[0] for r in rows))
        for lane in packets.values():
            self.assertEqual(len({r.name for r in lane}),len(lane))

    def test_measurement_requires_committed_freeze(self):
        with patch.object(self.runner,"git",
                          side_effect=subprocess.CalledProcessError(128,"git")), \
             patch.object(self.runner,"packets") as load:
            with self.assertRaisesRegex(ValueError,"no committed Corpus D freeze"):
                self.runner.run()
            load.assert_not_called()
