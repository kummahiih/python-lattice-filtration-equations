import unittest
from fractions import Fraction as F

from lattice_filtration_equations.slope_polygon_criterion import (
    a2_pair_controls, certify_candidates, failed_concavity,
    orthogonal_rank_minima, strict_local,
)


class SlopePolygonCriterionTests(unittest.TestCase):
    def test_strict_gap_and_ties(self):
        p = orthogonal_rank_minima((4, 1, 4, 1))
        self.assertEqual(p, (1, 1, 1, 4, 16))
        self.assertEqual(certify_candidates(p, p, ((2, 1), (2, 4), (1, 1), (3, 4))), (0,))
        self.assertEqual(certify_candidates(p, p, ()), ())

    def test_global_checks_are_independent(self):
        p, planes = a2_pair_controls()
        self.assertEqual(p, (1, 2, 3, 6, 9))
        self.assertEqual(set(planes), {(1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1)})
        self.assertEqual(failed_concavity(p), (1, 3))
        self.assertTrue(strict_local(p[2], p[1], p[3]))
        with self.assertRaisesRegex(ValueError, "not concave"):
            certify_candidates(p, p, ((2, 3),))
        self.assertEqual(failed_concavity((2, 2, 2)), ())
        self.assertTrue(strict_local(1, 2, 2))
        with self.assertRaisesRegex(ValueError, "not a majorant"):
            certify_candidates((1, 1, 1), (2, 2, 2), ((1, 1),))

    def test_flat_and_stricter_majorant(self):
        self.assertEqual(certify_candidates((1, 1, 1), (1, 1, 1), ((1, 1),)), ())
        p = (1, 1, 4)
        self.assertEqual(certify_candidates(p, (F(1, 2), F(1, 2), 4), ((1, 1),)), (0,))
        self.assertEqual(certify_candidates(p, (F(1, 4), F(1, 2), 4), ((1, 1),)), ())

    def test_exact_domain(self):
        with self.assertRaisesRegex(ValueError, "positive exact"):
            failed_concavity((1, 1.0, 4))
        with self.assertRaisesRegex(ValueError, "interior rank"):
            certify_candidates((1, 1, 4), (1, 1, 4), ((2, 4),))
        with self.assertRaisesRegex(ValueError, "contradicts"):
            certify_candidates((1, 2, 8), (1, 2, 8), ((1, 1),))
