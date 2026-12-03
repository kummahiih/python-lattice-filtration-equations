"""Structural tests for the draft, with no B lexing, encoding or scores."""
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from lattice_filtration_equations.mdl_assembly import assemble_corpus_a
from lattice_filtration_equations.mdl_b_assembly import assemble_corpus_b, B_ADDED_TARGETS, CORPUS_B_TARGETS
from lattice_filtration_equations.mdl_measure import LANES, proof_digest


ROOT = Path(__file__).resolve().parents[1] / "research" / "mdl"


class CorpusBDraftTests(unittest.TestCase):
    def test_exact_frozen_a_prefix_and_closed_b_targets(self):
        with patch("lattice_filtration_equations.mdl_records.tokenize") as tokenize, \
             patch("lattice_filtration_equations.mdl_measure.encode") as encode:
            packets, common = assemble_corpus_b(ROOT)
        tokenize.assert_not_called()
        encode.assert_not_called()
        prefix, shared = assemble_corpus_a(ROOT / "corpus-a")
        self.assertEqual(tuple(packets), LANES)
        self.assertEqual(common[:len(shared)], shared)
        registers = []
        for lane in LANES:
            packet = packets[lane]
            self.assertEqual(packet[:len(prefix[lane])], prefix[lane])
            by_id = {}
            for row in packet:
                self.assertNotIn(row.name, by_id)
                self.assertTrue(set(row.refs) <= by_id.keys(), (lane, row.name))
                by_id[row.name] = row
            for key in CORPUS_B_TARGETS:
                self.assertIn(by_id[key].kind, {"definition", "statement", "lemma"})
                if by_id[key].kind == "statement":
                    self.assertIn(key, by_id[key + "-proof"].refs)
            shares = tuple(row for row in packet if row.name in common)
            self.assertEqual(tuple(row.name for row in shares), common)
            registers.append(shares)
        self.assertTrue(all(reg == registers[0] for reg in registers[1:]))

    def test_review_and_optional_preregistration_are_data_only(self):
        packets, common = assemble_corpus_b(ROOT)
        evidence = json.loads((ROOT / "corpus-b" / "review-evidence.json").read_text())
        self.assertEqual(tuple(row["target"] for row in evidence), B_ADDED_TARGETS)
        for row in evidence:
            self.assertTrue(row["source_span"])
            self.assertEqual(tuple(lane for lane, _ in row["lane_evidence"]), LANES)
        freeze = ROOT / "corpus-b" / "freeze.json"
        if freeze.exists():
            frozen = json.loads(freeze.read_text())
            self.assertEqual(tuple(frozen["targets"]), CORPUS_B_TARGETS)
            self.assertEqual(tuple(frozen["common"]), common)
            self.assertEqual(frozen["digests"], [[lane, proof_digest(packets[lane])] for lane in LANES])
