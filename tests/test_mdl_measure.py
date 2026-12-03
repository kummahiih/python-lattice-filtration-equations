from dataclasses import replace
import unittest
from unittest.mock import patch
from unicodedata import unidata_version

from lattice_filtration_equations.mdl_measure import (
    Freeze, LANES, Review, measure_frozen, proof_digest, _measure_sections,
)
from lattice_filtration_equations.mdl_records import RECORD_VERSION, Record


class SyntheticMeasurementTests(unittest.TestCase):
    def setUp(self):
        common = Record("import", "base", (), "Positive values have the usual order.")
        claim = Record("statement", "fixture", ("base",), "If x<y then x<=y.")
        proof = Record("proof", "fixture-proof", ("fixture", "base"), "Forget strictness.")
        self.records = (common, claim, proof)
        self.lanes = {k: self.records for k in LANES}
        self.freeze = Freeze(
            status="accepted", corpus="synthetic", source_blob="1" * 40,
            review_commit="2" * 40, protocol=RECORD_VERSION,
            unicode_version=unidata_version, targets=("fixture",), common=("base",),
            digests=tuple((k, proof_digest(v)) for k, v in self.lanes.items()),
            reviews=(Review("fixture", "synthetic reviewer", "synthetic source",
                            tuple((k, f"{k} fixture checked") for k in LANES), "pass"),),
        )

    def test_exact_framing_ledger(self):
        out = _measure_sections((("x", "x"),))
        self.assertEqual((out.bits, out.framing_bits, out.dictionary_bits, out.reference_bits, out.tokens),
                         (88, 56, 16, 16, 2))

    def test_matched_lanes_are_not_charged_for_lane_labels(self):
        out = measure_frozen(self.freeze, self.lanes)
        self.assertEqual(out["conventional"], out["hybrid"])
        for row in out.values():
            self.assertEqual(row.bits, row.framing_bits + row.dictionary_bits + row.reference_bits)
            self.assertGreater(row.tokens, row.body_tokens)

    def test_review_and_digest_rejections_happen_before_lexing(self):
        with patch("lattice_filtration_equations.mdl_measure.packet_sections") as lex:
            with self.assertRaisesRegex(ValueError, "must be frozen"):
                measure_frozen(replace(self.freeze, status="draft"), self.lanes)
            with self.assertRaisesRegex(ValueError, "reviewed evidence"):
                measure_frozen(replace(self.freeze, reviews=()), self.lanes)
            with self.assertRaisesRegex(ValueError, "accepted digest"):
                measure_frozen(self.freeze, self.lanes | {"hybrid": self.records[:-1]})
            lex.assert_not_called()

    def test_changed_common_record_is_rejected_even_with_a_new_digest(self):
        altered = (replace(self.records[0], body="Unrelated background."), *self.records[1:])
        lanes = self.lanes | {"hybrid": altered}
        digests = tuple((k, proof_digest(v)) for k, v in lanes.items())
        with self.assertRaisesRegex(ValueError, "common record"):
            measure_frozen(replace(self.freeze, digests=digests), lanes)

    def test_missing_proof_cannot_be_frozen_merely_by_hashing(self):
        lanes = {k: self.records[:-1] for k in LANES}
        digests = tuple((k, proof_digest(v)) for k, v in lanes.items())
        with self.assertRaisesRegex(ValueError, "statement lacks"):
            measure_frozen(replace(self.freeze, digests=digests), lanes)
