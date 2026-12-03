from fractions import Fraction
from itertools import product
import unittest

from lattice_filtration_equations.hexagonal_slope_control import determinant_one, norm_fourth


class HexagonalSlopeTests(unittest.TestCase):
    def test_exact_finite_checks_and_metric_factor(self):
        self.assertEqual(determinant_one(), 1)
        self.assertEqual(norm_fourth(1, 0), Fraction(4, 3))
        self.assertEqual(norm_fourth(1, -1), Fraction(4, 3))
        self.assertEqual(norm_fourth(1, 1), 12)
        self.assertTrue(all(norm_fourth(x, y) >= Fraction(4, 3)
                            for x, y in product(range(-4, 5), repeat=2) if x or y))
