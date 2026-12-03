import unittest
from fractions import Fraction as F

from lattice_filtration_equations.slope_vanishing import worked_example


class SlopeVanishingTests(unittest.TestCase):
    def test_strictness_and_typed_image_factorization(self):
        c = worked_example()
        self.assertEqual((c.quotient_sq, c.norm_sq, c.image_sq, c.index), (1, 4, 4, 1))
        self.assertEqual(c.graph_edges, (("J", "N"), ("M", "J"), ("M", "N"),
                                          ("M", "Q"), ("Q", "J"), ("Q", "N")))
        self.assertTrue(c.real_bound and c.target_equal)
        self.assertFalse(c.map_zero or c.target_strict)

    def test_index_and_sign(self):
        for shear in (0, 1, -3):
            c = worked_example(-3, target_sq=F(5, 2), shear=shear)
            self.assertEqual((c.norm_sq, c.image_sq, c.index), (F(45, 2), F(45, 2), 3))
            self.assertEqual(c.fake_norm_sq, c.norm_sq/(1 + shear**2))
            self.assertTrue(c.real_bound)
            self.assertFalse(c.target_equal or c.target_strict)

    def test_false_norm_bound_is_not_a_proof(self):
        c = worked_example(cap_sq=2)
        self.assertEqual(c.fake_norm_sq, 2)
        self.assertTrue(c.target_strict)
        self.assertFalse(c.real_bound or c.map_zero)

    def test_zero_and_exact_inputs(self):
        c = worked_example(0, cap_sq=1)
        self.assertTrue(c.map_zero and c.target_strict and c.real_bound)
        self.assertEqual((c.norm_sq, c.quotient_sq, c.image_sq, c.index, c.graph_edges),
                         (0, None, None, None, ()))
        for kwargs in ({"cap_sq": 0}, {"target_sq": 4.0}, {"shear": True}):
            with self.assertRaises(ValueError):
                worked_example(**kwargs)
