from fractions import Fraction as F
import unittest

from lattice_filtration_equations.degree_laws import (
    degree_certificate, determinant_only_control, index_identity, worked_example,
)
from lattice_filtration_equations.transformations import Lattice, LatticeMap


class DegreeLawTests(unittest.TestCase):
    def test_exact_additivity_image_and_index(self):
        c = worked_example()
        self.assertEqual((c.ambient_sq, c.kernel_sq, c.quotient_sq), (8, 3, F(8, 3)))
        self.assertEqual((c.image_sq, c.index), (2, 2))
        self.assertTrue(c.operator_bound and c.exterior_bound)

    def test_sharp_bound_and_expansive_control(self):
        self.assertFalse(worked_example(target_sq=1).operator_bound)
        c = worked_example(F(3, 2), 1)
        self.assertTrue(c.operator_bound and c.exterior_bound)
        self.assertEqual(c.image_sq, c.bound_sq*c.quotient_sq)

    def test_determinant_bound_does_not_imply_operator_bound(self):
        c = determinant_only_control()
        self.assertEqual((c.rank, c.index, c.image_sq), (2, 1, 1))
        self.assertFalse(c.operator_bound)
        self.assertTrue(c.exterior_bound)

    def test_rank_two_exterior_power_and_proper_span(self):
        M = Lattice("M", ((2, 0, 0), (0, 3, 0), (0, 0, 5)))
        N = Lattice("N", ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
        f = LatticeMap(M, N, ((0, 2, 0), (0, 0, 3), (0, 0, 0)))
        B = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        c = degree_certificate(f, B, 1, 2)
        self.assertEqual((c.rank, c.quotient_sq, c.image_sq), (2, 15, 36))
        self.assertGreater(c.image_sq, c.bound_sq*c.quotient_sq)
        self.assertTrue(c.operator_bound and c.exterior_bound)
        self.assertIsNone(c.index)
        with self.assertRaisesRegex(ValueError, "whole kernel"):
            degree_certificate(LatticeMap(M, N, ((0, 0, 0), (0, 0, 3), (0, 0, 0))),
                               B, 1, 2)
        with self.assertRaisesRegex(ValueError, "not killed"):
            degree_certificate(f, ((0, 1, 0), (1, 0, 0), (0, 0, 1)), 1, 2)

    def test_index_uses_target_metric_not_source(self):
        M, N = Lattice("M", ((12,),)), Lattice("N", ((3,),))
        self.assertEqual(index_identity(LatticeMap(M, N, ((-3,),))), (3, 27, 3))
