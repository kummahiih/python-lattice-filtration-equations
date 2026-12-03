import unittest

from lattice_filtration_equations.isometry_congruence import congruence_witness, projection_witness


class IsometryCongruenceTests(unittest.TestCase):
    def test_isometry_and_modulus_controls(self):
        self.assertEqual(congruence_witness(), ((True, True, False, False), (False, True)))

    def test_orthogonality_does_not_decide_dual_integrality(self):
        self.assertEqual(projection_witness(), ((True, True), (True, False), (True, True), True))
