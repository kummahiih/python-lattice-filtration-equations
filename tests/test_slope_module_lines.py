import unittest
from fractions import Fraction as F

from lattice_filtration_equations.slope_module_lines import compare_normalized_det, degree_four_line


class ModuleLineTests(unittest.TestCase):
    def test_strict_index_and_hadamard(self):
        r = degree_four_line()
        self.assertEqual((r.axes, r.index, r.saturated_det_sq), ((0, 1, 2, 3), 16, 49))
        self.assertEqual((r.cyclic_det_sq, r.vector_norm_sq, r.hadamard_bound_sq), (12544, 12, 20736))
        self.assertLess(r.cyclic_det_sq, r.hadamard_bound_sq)

    def test_same_support_but_hadamard_equality(self):
        skew, ortho = degree_four_line(-2), degree_four_line(-2, skew=False)
        self.assertEqual((skew.axes, skew.index), (ortho.axes, ortho.index))
        self.assertEqual(ortho.cyclic_det_sq, ortho.hadamard_bound_sq)
        self.assertEqual(degree_four_line(1).index, 1)

    def test_exact_trichotomy(self):
        self.assertEqual(compare_normalized_det(49, 4, 3, 1), -1)
        self.assertEqual(compare_normalized_det(49, 4, 49, 4), 0)
        self.assertEqual(compare_normalized_det(49, 4, F(4, 5), 1), 1)
        for args in ((1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1.0, 1), (1, 1, 1, 0)):
            with self.assertRaises(ValueError):
                compare_normalized_det(*args)
