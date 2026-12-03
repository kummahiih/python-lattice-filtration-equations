from fractions import Fraction
import unittest

from lattice_filtration_equations.tensor_square_chart import (
    difference_minors, highest_coefficient, tensor_highest_coefficient,
)


class TensorSquareChartTests(unittest.TestCase):
    def test_comultiplication_agrees_with_independent_minors(self):
        u, v = ((1, 2), (3, 5)), ((3, 1), (6, 9))
        expected = (1, -1, 11)
        self.assertEqual(difference_minors(u, v), expected)
        self.assertEqual(tuple(highest_coefficient(u, v, c) for c in range(3)), expected)
        self.assertEqual(highest_coefficient(u, v, 1, include_map_sign=False), 1)
        self.assertEqual(tensor_highest_coefficient(u, v, (1, 2)), -11)
        self.assertEqual(tensor_highest_coefficient(v, u, (1, 2)), 11)

    def test_rank_one_difference_is_not_zero_and_full_minor_vanishes(self):
        u = ((1, 2), (3, 5))
        v = ((2, Fraction(5, 2)), (5, 6))
        self.assertEqual(difference_minors(u, v), (1, Fraction(1, 2), 0))
        self.assertEqual(tuple(highest_coefficient(u, v, c) for c in range(3)),
                         (1, Fraction(1, 2), 0))
