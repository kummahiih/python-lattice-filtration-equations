import unittest
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.slope_threshold_projection import (
    orthogonal_cut, projection_witness,
)


class SlopeThresholdProjectionTests(unittest.TestCase):
    def test_tied_score_and_strict_quotient(self):
        e = (0, 0, 2)
        table = orthogonal_cut(e, 0)
        self.assertEqual(table.rank_best, (0, 0, 0, -2))
        self.assertEqual(table.coordinate_maximizers, ((), (0,), (1,), (0, 1)))
        self.assertEqual(table.largest, (0, 1))
        good = projection_witness(e, 0, (1,), table.largest)
        bad = projection_witness(e, 0, (1,), (0,))
        self.assertEqual((good.source_min, good.quotient_max, good.matrix), (0, -2, ((0,),)))
        self.assertEqual((bad.source_min, bad.quotient_max, bad.matrix), (0, 0, ((1,), (0,))))
        self.assertEqual(good.edges, bad.edges)
        self.assertTrue(good.source_passes and good.quotient_passes and good.vanishes)
        self.assertTrue(bad.source_passes and bad.contraction)
        self.assertFalse(bad.quotient_passes or bad.vanishes)

    def test_rank_bound_against_unordered_coordinate_scores(self):
        for e in product((-1, 0, 2), repeat=3):
            for t in (F(-3, 2), 0, F(1, 2), 2):
                result = orthogonal_cut(e, t)
                best = [None] * 4
                for flags in product((False, True), repeat=3):
                    g = sum(flags)
                    score = sum(-x-t for x, used in zip(e, flags) if used)
                    best[g] = score if best[g] is None else max(best[g], score)
                self.assertEqual(result.rank_best, tuple(best))
                self.assertEqual(result.largest, tuple(i for i, x in enumerate(e) if -x >= t))

    def test_source_premise_and_reordered_basis(self):
        witness = projection_witness((0, -1, 2), 0, (2, 1), (1, 0))
        self.assertEqual(witness.matrix, ((1, 0),))
        self.assertTrue(witness.contraction and witness.quotient_passes)
        self.assertFalse(witness.source_passes or witness.vanishes)

    def test_exact_input_and_endpoint_contract(self):
        with self.assertRaises(ValueError):
            orthogonal_cut((0, 1), 0.0)
        for axes, cut in (((), (0,)), ((0,), (0, 1)), ((0, 0), (0,))):
            with self.assertRaises(ValueError):
                projection_witness((0, 1), 0, axes, cut)
