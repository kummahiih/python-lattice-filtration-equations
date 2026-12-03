from fractions import Fraction
from itertools import combinations_with_replacement
import unittest

from lattice_filtration_equations.tensor_square_norms import (
    hook_content_count, monomial_rank_bound, width_ratio_control,
)


class TensorSquareNormsTests(unittest.TestCase):
    def test_exact_width_and_inadmissible_case(self):
        self.assertEqual(hook_content_count((1, 1), 1), 1)
        self.assertEqual(hook_content_count((1, 1), 3), 6)
        self.assertEqual(width_ratio_control((1, 1), (), 1, 3, 2), (6, 4))
        self.assertEqual(hook_content_count((2,), 1), 0)
        with self.assertRaises(ValueError):
            width_ratio_control((2,), (), 1, 3, 2)
        self.assertEqual(monomial_rank_bound(4, 2), 15)

    def test_width_ratio_is_not_its_reciprocal(self):
        shapes = [()] + [xs[::-1] for l in range(1, 3)
                         for xs in combinations_with_replacement(range(1, 4), l)]
        for left in shapes:
            for right in shapes:
                a = max((1,) + left + right)
                actual, lower = width_ratio_control(left, right, a, a + 2, 2)
                self.assertGreaterEqual(actual, lower)
                if left or right:
                    self.assertLess(Fraction(1, actual), lower)
