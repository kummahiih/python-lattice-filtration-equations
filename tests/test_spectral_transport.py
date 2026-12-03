from fractions import Fraction as F
import unittest

from lattice_filtration_equations.spectral_transport import floor_dyadic, spectral_witness


class SpectralTransportTests(unittest.TestCase):
    def test_exact_place_control(self):
        self.assertEqual(spectral_witness(),
                         ((F(2, 3), F(1, 3), F(1, 4)), ["input:minus"], (True, False)))

    def test_floor_respects_dyadic_boundary(self):
        self.assertEqual(floor_dyadic(F(63, 64)), F(1, 2))
        self.assertEqual(floor_dyadic(F(1, 4)), F(1, 4))
        self.assertEqual(floor_dyadic(F(17, 4)), F(4))
        with self.assertRaises(ValueError):
            floor_dyadic(0)
