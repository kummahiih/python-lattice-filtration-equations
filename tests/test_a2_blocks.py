import unittest
from fractions import Fraction as F

from lattice_filtration_equations.a2_blocks import (
    canonical_ranks, certify_a2_flag, collective_tail, diagram,
    verify_universal_identities, COLLECTIVE_BASIS,
)
from lattice_filtration_equations.coupled_examples import block_gram, certify_flag, units
from lattice_filtration_equations.semantics import context_equal


class A2BlockTests(unittest.TestCase):
    def family(self, p, b=F(5,4), x=1, y=-2):
        return collective_tail(p,F(13,4),b,F(13,4),x,y)

    def test_universal_identities(self):
        self.assertTrue(verify_universal_identities())

    def test_strict_collective_flag(self):
        f = self.family(2)
        self.assertTrue(f.canonical)
        self.assertEqual(canonical_ranks(f), (0,2,6))
        self.assertEqual(f.basis[:2], ((1,0,1,0,1,0),(0,1,0,1,0,1)))
        self.assertEqual([q.det_squared for q in f.quotients], [12,729])
        self.assertEqual(f.cumulative_det_squared, (1,12,8748))
        self.assertEqual(f.quotients[1].gram,
                         block_gram(((F(13,4),F(5,4)),(F(5,4),F(13,4)))))
        # The old generic certifier remains deliberately restricted.
        with self.assertRaises(ValueError):
            certify_flag(f.gram,f.basis,f.ranks)
        e,t = diagram(f)
        self.assertTrue(context_equal(e,t))
        self.assertEqual(str(t), "C(Z) * C(W) * C(L)")

    def test_wall_and_decreasing(self):
        f = self.family(3)
        self.assertFalse(f.canonical)
        self.assertEqual(canonical_ranks(f), (0,6))
        self.assertEqual(f.quotients[0].compare_slope(f.quotients[1]), 0)
        e,t = diagram(f)
        self.assertTrue(context_equal(e,t))
        self.assertEqual(str(t), "C(Z) * C(L)")
        f = self.family(4)
        self.assertEqual([q.semistable for q in f.quotients], [True,True])
        self.assertIsNone(canonical_ranks(f))
        with self.assertRaises(ValueError):
            diagram(f)

    def test_sign_and_rational_specialization(self):
        f = self.family(F(7,3), F(-5,4), F(-2,3), F(5,7))
        self.assertEqual(canonical_ranks(f), (0,2,6))
        self.assertEqual(f.quotients[0].det_squared,F(49,3))
        self.assertEqual(f.quotients[1].det_squared,729)

    def test_unstable_binary_tail(self):
        f = collective_tail(F(1,2),4,-8,17,0,0)
        self.assertTrue(f.increasing)
        self.assertFalse(f.quotients[1].semistable)
        self.assertIsNone(canonical_ranks(f))

    def test_nonreduced_semistable_binary_tail(self):
        f = collective_tail(2,1,-2,5,0,1)
        # determinant 1, equal-slope binary lattice after reduction.
        self.assertTrue(f.quotients[1].semistable)
        self.assertIsNone(canonical_ranks(f))

    def test_general_supplied_blocks(self):
        k = ((1,0,0),(0,1,0),(0,0,3))
        f = certify_a2_flag(k,units(3),(0,2,3))
        self.assertTrue(f.canonical)
        self.assertEqual(canonical_ranks(f),(0,4,6))
        g = certify_a2_flag(k,units(3),(0,1,2,3))
        self.assertEqual(canonical_ranks(g),(0,4,6))
        self.assertEqual(f.cumulative_det_squared[1],
                         g.cumulative_det_squared[2])
        self.assertEqual(g,certify_flag(g.gram,g.basis,g.ranks))

    def test_invalid_inputs(self):
        for args in ((0,3,1,3,0,0),(1,1,2,4,0,0),(1,1,0,1,0.5,0),
                     (True,1,0,1,0,0)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                collective_tail(*args)
        for k,b,r in (
                (((1,2),(0,1)),units(2),(0,2)),
                (((1,2),(2,1)),units(2),(0,2)),
                (((1,0),(0,1)),((2,0),(0,1)),(0,2)),
                (((1,0),(0,1)),units(2),(0,0,2)),
                (((1,0),(0,1)),units(2),(0,True,2)),
                (((1,0,0),(0,1,0),(0,0,1)),COLLECTIVE_BASIS,(0,3))):
            with self.subTest(k=k,b=b,r=r), self.assertRaises(ValueError):
                certify_a2_flag(k,b,r)


if __name__ == "__main__":
    unittest.main()
