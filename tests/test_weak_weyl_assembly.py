from fractions import Fraction
import unittest

from lattice_filtration_equations.weak_weyl_assembly import assembly_control


class WeakWeylAssemblyTests(unittest.TestCase):
    def test_right_gram_schmidt_and_kernel_order(self):
        c = assembly_control()
        self.assertEqual(c["triangular_tests"], ((1, 0), (1, 1)))
        self.assertEqual(c["upper_residual"], (Fraction(-1, 2), Fraction(1, 2)))
        self.assertEqual(c["norms_squared"], (5, Fraction(1, 2)))
        self.assertTrue(c["upper_test_preserved"])
        self.assertTrue(c["cross_zero"])
        self.assertTrue(c["agrees_on_later_kernel"])
        self.assertFalse(c["agrees_off_later_kernel"])

    def test_reversed_basis_still_orthogonal_but_not_triangular(self):
        c = assembly_control()
        self.assertTrue(c["reversed_cross_zero"])
        self.assertEqual(c["reversed_lower_test_at_upper"], Fraction(-3, 5))
