import unittest
from fractions import Fraction as F

from lattice_filtration_equations.slope_shift_chain import chain_example, descend, shifted_example
from lattice_filtration_equations.transformations import Lattice, LatticeMap, prefix_quotient


class SlopeShiftChainTests(unittest.TestCase):
    def test_exact_shift_and_wrong_cut(self):
        c = shifted_example()
        self.assertEqual((c.norm_sq, c.shifted_cut, c.unshifted_cut), (4, (0,), ()))
        self.assertTrue(c.shifted_zero)
        self.assertFalse(c.unshifted_zero)

    def test_skew_chain_both_comparisons_strict(self):
        a, q, induced = chain_example()
        self.assertEqual((a, q, induced), (5, F(4, 5), ((1,),)))
        self.assertLess(q, 1)  # piece max slope > ambient max slope
        self.assertGreater(a, 4)  # piece min slope < ambient min slope

    def test_graph_shortcut_not_a_proof_of_descent(self):
        M, T = Lattice("M", ((5, 1), (1, 1))), Lattice("T", ((1,),))
        q = prefix_quotient(M, 1, "Q").map
        s = LatticeMap(q.target, M, ((0,), (1,)))
        with self.assertRaisesRegex(ValueError, "does not descend"):
            descend(q, LatticeMap(M, T, ((1, 2),)), s)
        with self.assertRaisesRegex(ValueError, "right inverse"):
            descend(q, LatticeMap(M, T, ((0, 2),)), LatticeMap(q.target, M, ((0,), (2,))))
        self.assertEqual(descend(q, LatticeMap(M, T, ((0, 0),)), s).matrix, ((0,),))
