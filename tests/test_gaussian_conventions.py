import unittest
from fractions import Fraction as F

from lattice_filtration_equations.gaussian_conventions import covariance_witness, mass_witness


class GaussianConventionsTests(unittest.TestCase):
    def test_self_adjointness_and_dual_transport(self):
        self.assertEqual(covariance_witness(), (False, True, ((6, 6), (6, 9))))

    def test_shifted_normalizer_and_cross_term(self):
        order, diagonal, cross, symmetric_weights, coupled_weights = mass_witness()
        self.assertEqual(order, (True, True))
        self.assertEqual(diagonal, ())
        self.assertEqual(cross, (("left:0", "right:1"), ("left:1", "right:0")))
        self.assertEqual(symmetric_weights, (F(1, 512), F(1, 512)))
        self.assertEqual(coupled_weights, (F(1, 8192), F(1, 32)))
