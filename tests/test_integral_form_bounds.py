from fractions import Fraction as F
import unittest

from lattice_filtration_equations.integral_form_bounds import integral_form_witness


class IntegralFormBoundsTests(unittest.TestCase):
    def test_slope_and_distinct_index_products(self):
        self.assertEqual(integral_form_witness(),
                         (((4, F(1, 4)), 4, True, (False, False)),
                          ((8, 12, F(1, 2), F(3, 4)), 12, ((0, 1),), (1,), 16)))
