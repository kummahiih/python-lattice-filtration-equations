import unittest
from fractions import Fraction as F

from lattice_filtration_equations.gaussian_tilt import diagonal_witness, square_witness


class GaussianTiltTests(unittest.TestCase):
    def test_quadratic_exact_witness(self):
        coeff, det_sq, exponent, x, support = diagonal_witness()
        self.assertEqual((coeff, det_sq), ((F(5, 6), F(1, 2)), F(12, 5)))
        self.assertEqual((exponent, x, support), (F(-2, 3), F(2, 3), ("e1",)))

    def test_linear_shift_sign(self):
        original, translated, wrong = square_witness()
        self.assertEqual((original, translated, wrong), (F(-3, 4), F(-3, 4), F(-17, 4)))
        for v in ((0, 0), (1, 0), (0, 1), (-1, 4), (F(1, 3), F(-1, 4))):
            a, b, _ = square_witness(v)
            self.assertEqual(a, b)
        with self.assertRaises(ValueError):
            square_witness((0.5, 0.5))
