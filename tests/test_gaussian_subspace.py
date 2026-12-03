import unittest
from fractions import Fraction as F

from lattice_filtration_equations.gaussian_subspace import deformation_witness, mass_comparisons


class GaussianSubspaceTests(unittest.TestCase):
    def test_tangent_and_reciprocal_dual_changes(self):
        tangent, hard, soft = deformation_witness()
        self.assertEqual(tangent, ("e0",))
        self.assertEqual(hard, (True, False, F(4), F(1, 4)))
        self.assertEqual(soft, (True, False, F(2), F(1, 2)))

    def test_strict_rational_mass_comparisons(self):
        self.assertEqual(mass_comparisons(), (True, True, True))
