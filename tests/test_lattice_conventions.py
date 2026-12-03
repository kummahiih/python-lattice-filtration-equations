import unittest
from fractions import Fraction as F

from lattice_filtration_equations.lattice_conventions import integral_witness, relative_witness


class LatticeConventionsTests(unittest.TestCase):
    def test_dual_and_full_rank_indices(self):
        w = integral_witness()
        self.assertEqual((w.gram_det, w.dual_index), (3, 3))
        self.assertEqual(w.dual_gram, ((F(2, 3), F(-1, 3)), (F(-1, 3), F(2, 3))))
        self.assertEqual((w.rank_set_index, w.rank_set_max_norm_sq), (2, 8))

    def test_identical_cross_support_does_not_decide_index_or_splitting(self):
        w = integral_witness()
        self.assertTrue(w.same_control_support)
        self.assertEqual(w.cross_support, (("left:0", "right:1"), ("left:1", "right:0")))
        self.assertEqual((w.control_dual_index, w.control_adapted_gram), (1, ((1, 0), (0, 1))))

    def test_semidefinite_relative_order(self):
        self.assertEqual(relative_witness(), (F(4, 3), F(1), (1, -1)))
