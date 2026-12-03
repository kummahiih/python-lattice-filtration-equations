from pathlib import Path
import json
import unittest
from unittest.mock import patch

from lattice_filtration_equations.mdl_assembly import assemble_corpus_a, CORPUS_A_TARGETS
from lattice_filtration_equations.mdl_measure import LANES, proof_digest


ROOT = Path(__file__).resolve().parents[1] / "research" / "mdl" / "corpus-a"


class CorpusADraftAssemblyTests(unittest.TestCase):
    def test_reads_drafts_without_tokenizing_or_measuring(self):
        with patch("lattice_filtration_equations.mdl_records.tokenize") as tokenize, \
             patch("lattice_filtration_equations.mdl_measure.encode") as encode:
            streams, common = assemble_corpus_a(ROOT)
        tokenize.assert_not_called()
        encode.assert_not_called()
        self.assertEqual(tuple(streams), LANES)
        self.assertEqual(streams["hybrid"], streams["conventional"])
        self.assertNotEqual(streams["category"], streams["conventional"])
        registers = []
        for lane in LANES:
            seen = set()
            for row in streams[lane]:
                self.assertNotIn(row.name, seen)
                self.assertTrue(set(row.refs) <= seen, (lane, row.name))
                seen.add(row.name)
            self.assertTrue(set(CORPUS_A_TARGETS) <= seen)
            shares = tuple(row for row in streams[lane] if row.name in common)
            self.assertEqual(tuple(row.name for row in shares), common)
            registers.append(shares)
        self.assertTrue(all(reg == registers[0] for reg in registers[1:]))

    def test_source_keeps_candidate_family_distinct_from_a_member(self):
        streams, _ = assemble_corpus_a(ROOT)
        original = {row.name: row.body for row in streams["original"]}
        self.assertIn("for all W in calW", original["a11-candidate-polygon"])
        self.assertIn("p_calW(rk W)", original["a11-candidate-polygon"])
        self.assertIn("some X in calW", original["a11-recover-terms-proof"])

    def test_review_roster_and_optional_preregistration_without_encoding(self):
        streams, common = assemble_corpus_a(ROOT)
        evidence = json.loads((ROOT / "review-evidence.json").read_text(encoding="utf-8"))
        self.assertEqual(tuple(row["target"] for row in evidence), CORPUS_A_TARGETS)
        for row in evidence:
            self.assertTrue(row["source_span"])
            self.assertEqual(tuple(lane for lane, _ in row["lane_evidence"]), LANES)
            self.assertTrue(all(note for _, note in row["lane_evidence"]))
        preregistration = ROOT / "freeze.json"
        if preregistration.exists():
            frozen = json.loads(preregistration.read_text(encoding="utf-8"))
            self.assertEqual(tuple(frozen["targets"]), CORPUS_A_TARGETS)
            self.assertEqual(tuple(frozen["common"]), common)
            self.assertEqual(frozen["digests"], [[lane, proof_digest(streams[lane])] for lane in LANES])
