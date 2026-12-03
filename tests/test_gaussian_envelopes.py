import unittest
from fractions import Fraction as F

from lattice_filtration_equations.gaussian_envelopes import cutoff_witness, shear_rows, skew_witness


class GaussianEnvelopeTests(unittest.TestCase):
    def test_gaussian_ball_with_two_scales_and_cutoff_control(self):
        self.assertEqual(cutoff_witness(), (True, True, F(1, 128)))

    def test_residual_basis_dependence(self):
        self.assertEqual(shear_rows(F(0)), ())
        self.assertEqual(shear_rows(F(-1, 2)), (("z2", "row1"),))
        with self.assertRaises(ValueError):
            shear_rows(0.5)

    def test_centered_factorization_is_strict(self):
        rows, gap = skew_witness()
        self.assertEqual(rows, (("z2", "row1"),))
        self.assertGreater(gap, F(1, 100))
