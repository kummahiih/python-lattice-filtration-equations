import unittest
from fractions import Fraction as F

from lattice_filtration_equations.module_definition import restriction_witness


class ModuleDefinitionTests(unittest.TestCase):
    def test_graph_orbits_and_module_ranks(self):
        w = restriction_witness()
        self.assertEqual((w.z_rank, w.degrees, w.module_ranks), (4, (4, 2), (1, 2)))
        self.assertEqual((w.original_orbit, w.squared_orbit), ((0, 1, 2, 3), (0, 2)))

    def test_metric_quotient_dual_and_negative_control(self):
        w = restriction_witness()
        self.assertEqual(w.quotient_gram, ((F(7, 3), 0), (0, F(7, 3))))
        self.assertEqual(w.quotient_action, ((0, -1), (1, 0)))
        self.assertEqual(w.dual_action, ((0, 0, -1, 0), (0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 0)))
        self.assertEqual(w.control, (True, True, False))
