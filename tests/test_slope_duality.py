from fractions import Fraction as F
import unittest

from lattice_filtration_equations.slope_duality import duality_certificate, worked_example


class SlopeDualityTests(unittest.TestCase):
    def test_nonorthogonal_quotient_and_annihilator(self):
        c = worked_example()
        self.assertEqual(c.quotient_gram, ((2,),))
        self.assertEqual(c.annihilator_gram, ((F(1, 2),),))
        self.assertEqual(c.dual_quotient_gram, ((F(1, 4),),))
        self.assertEqual(c.sublattice_dual_gram, c.dual_quotient_gram)
        self.assertNotEqual(c.dual_quotient_gram, ((F(3, 8),),))

    def test_transpose_and_metric_adjoint_are_not_the_same_map(self):
        c = worked_example()
        self.assertEqual(c.quotient_transpose, ((0,), (1,)))
        self.assertEqual(c.quotient_adjoint, ((F(-1, 2),), (1,)))

    def test_rank_three_and_nontrivial_basis(self):
        G = ((4, 2, 0), (2, 3, 0), (0, 0, 5))
        B = ((1, 0, 0), (-1, 1, 0), (0, 0, 1))
        c = duality_certificate(G, B, 1)
        self.assertEqual(c.quotient_gram, ((F(8, 3), 0), (0, 5)))
        self.assertEqual(c.annihilator_gram, ((F(3, 8), 0), (0, F(1, 5))))
        self.assertEqual(c.dual_quotient_gram, ((F(1, 3),),))
        self.assertEqual(c.sublattice_dual_gram, c.dual_quotient_gram)

    def test_rejects_nonunimodular_prefix_completion(self):
        with self.assertRaisesRegex(ValueError, "unimodular"):
            duality_certificate(((1, 0), (0, 1)), ((2, 0), (0, 1)), 1)
