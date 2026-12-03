import unittest

from lattice_filtration_equations.slope_module_bridge import (
    coordinate_closure, example_10_2, gaussian_example, nonunit_control,
)
from lattice_filtration_equations.transformations import Lattice, LatticeMap


class SlopeModuleBridgeTests(unittest.TestCase):
    def test_gaussian_ranks_and_line_completion(self):
        r = gaussian_example()
        self.assertEqual((r.euclidean_ranks, r.module_ranks), ((0, 2, 4), (0, 1, 2)))
        self.assertTrue(r.isometry)
        self.assertEqual(r.cutoff, (0, 1))
        self.assertEqual(r.one_line_completion, r.cutoff)

    def test_original_orthogonal_example(self):
        self.assertEqual(example_10_2(), ((), (0,), (0, 1, 2), (0, 1, 2, 3)))

    def test_nonisometric_control(self):
        self.assertEqual(nonunit_control(), (False, (0, 1)))

    def test_forward_closure_support_not_signed_permutation(self):
        M = Lattice("M", ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
        f = LatticeMap(M, M, ((1, 0, 0), (2, 0, 0), (0, 3, 0)))
        self.assertEqual(coordinate_closure(f, (0,)), (0, 1, 2))
        self.assertEqual(coordinate_closure(f, (2,)), (2,))
        self.assertEqual(coordinate_closure(f, ()), ())
        with self.assertRaises(ValueError):
            coordinate_closure(f, (3,))
