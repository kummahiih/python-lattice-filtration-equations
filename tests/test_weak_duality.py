from fractions import Fraction
import unittest

from lattice_filtration_equations.weak_duality import exact_control


class WeakDualityTests(unittest.TestCase):
    def test_exact_bound_and_two_failed_premises(self):
        r = exact_control()
        self.assertEqual(r.flag_norm_squared, (Fraction(1, 4), Fraction(4)))
        self.assertTrue(r.form_integral)
        self.assertEqual(r.first_degree_factor, r.relative_bound)
        self.assertEqual(r.relative_bound, 4)
        self.assertTrue(r.nonintegral_form)
        self.assertLess(r.nonintegral_relative_bound, r.first_degree_factor)
        self.assertLess(r.other_axis_bound, r.first_degree_factor)
