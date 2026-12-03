from pathlib import Path
import unittest

from lattice_filtration_equations.mdl_c_assembly import (
    _b_prefix, _overlay, _validate_links, assemble_corpus_c,
)
from lattice_filtration_equations.mdl_measure import LANES
from lattice_filtration_equations.mdl_records import Record


class CorpusCAssemblyTests(unittest.TestCase):
    def test_pinned_b_prefix_reopens_unchanged(self):
        root = Path(__file__).resolve().parents[1] / "research" / "mdl"
        packets, shared = _b_prefix(root)
        self.assertEqual(tuple(packets), LANES)
        self.assertTrue(shared)
        self.assertTrue(all(any(r.name == "b07-intersection-determinant"
                                for r in packet) for packet in packets.values()))

    def test_complete_draft_keeps_every_lane_prefix_exact(self):
        root = Path(__file__).resolve().parents[1] / "research" / "mdl"
        before, _ = _b_prefix(root)
        after, common = assemble_corpus_c(root)
        self.assertIn("bg-c-integral-form-image", common)
        for lane, prefix in before.items():
            self.assertEqual(after[lane][:len(prefix)], prefix)
        self.assertTrue(any(r.name == "ce-later-component-interface"
                            for r in after["category"][len(before["category"]):]))
        self.assertFalse(any(r.name == "ce-later-component-interface"
                             for r in after["hybrid"][len(before["hybrid"]):]))

    def test_overlay_cannot_change_a_statement_or_duplicate_proof(self):
        statement = Record("statement", "claim", (), "fixed statement")
        proof = Record("proof", "proof", ("claim",), "conventional")
        other = Record("proof", "proof", ("claim",), "category")
        self.assertEqual(_overlay((statement, proof), (other,)), (statement, other))
        with self.assertRaises(ValueError):
            _overlay((statement, proof), (Record("statement", "claim", (), "changed"),))
        with self.assertRaises(ValueError):
            _overlay((statement, proof), (other, other))

    def test_link_gate_rejects_forward_or_unresolved_references(self):
        statement = Record("statement", "claim", (), "body")
        proof = Record("proof", "proof", ("claim",), "body")
        _validate_links((statement, proof), ("claim",))
        with self.assertRaises(ValueError):
            _validate_links((proof, statement), ("claim",))
        with self.assertRaises(ValueError):
            _validate_links((statement, proof), ("missing",))
