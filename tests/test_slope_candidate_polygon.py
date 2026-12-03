import unittest
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.slope_candidate_polygon import (
    candidate_polygon, recover_large_gap,
)


class CandidatePolygonTests(unittest.TestCase):
    def test_selected_stage_and_equality_boundary(self):
        points = ((0, 0), (1, 0), (3, -10))
        self.assertEqual(candidate_polygon(3, points).values, (0, 0, -5, -10))
        self.assertEqual(recover_large_gap((0, 0, -4, -10), points, 1), ((1, 1),))
        with self.assertRaisesRegex(ValueError, "error bound"):
            recover_large_gap((0, 0, -4, -10), points, F(9, 10))

    def test_duplicate_rank_and_collinear_points(self):
        points = ((0, 0), (1, 2), (1, 2), (1, 1), (2, 1), (3, 0))
        cap = candidate_polygon(3, points)
        self.assertEqual(cap.witnesses, ((0, (0,)), (1, (1, 2)), (3, (5,))))
        self.assertEqual(recover_large_gap((0, 2, 1, 0), points, 0), ((1, 1), (1, 2)))

    def test_hull_matches_all_chords_with_missing_and_repeated_ranks(self):
        for choices in product((None, -2, 0, 1), repeat=3):
            points = ((0, 0), (4, -1)) + tuple((j, d) for j, d in enumerate(choices, 1)
                                               if d is not None) + ((2, -3),)
            expected = []
            for g in range(5):
                heights = [F(d) for j, d in points if g == j]
                heights.extend(F((b-g)*x + (g-a)*y, b-a)
                               for a, x in points for b, y in points if a <= g <= b and a < b)
                expected.append(max(heights))
            self.assertEqual(candidate_polygon(4, points).values, tuple(expected))

    def test_endpoint_and_exact_input_checks(self):
        with self.assertRaisesRegex(ValueError, "both endpoints"):
            candidate_polygon(2, ((1, 0), (2, -1)))
        with self.assertRaisesRegex(ValueError, "Inconsistent"):
            candidate_polygon(2, ((0, 0), (2, -1), (2, 0)))
        with self.assertRaisesRegex(ValueError, "exact degrees"):
            candidate_polygon(2, ((0, 0), (2, -1.0)))
        with self.assertRaisesRegex(ValueError, "not concave"):
            recover_large_gap((0, -2, -1), ((0, 0), (2, -1)), 2)
