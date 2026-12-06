import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from lattice_filtration_equations import context_equal,saturate
from lattice_filtration_equations.dual_examples import (
    inverse, determinant, rational_filtration, dual_filtration,
    orthogonal_dual, nonorthogonal_dual, oblique_split,
    adapted_oblique_split, dual_diamond, pair,
)


class DualExamplesTests(unittest.TestCase):
    def test_rational_metric_and_dual(self):
        d=nonorthogonal_dual()
        self.assertTrue(d.verify())
        self.assertEqual(d.dual_gram,((F(12,11),F(-7,11)),(F(-7,11),F(5,11))))
        self.assertEqual(d.primal[1].basis,((1,-1),))
        self.assertEqual(d.dual[1].basis,((1,1),))
        self.assertEqual(pair(d.primal[1].basis[0],d.dual[1].basis[0]),0)
        self.assertEqual([s.quotient_det_squared for s in d.primal[1:]],[F(3),F(11,3)])
        self.assertEqual([s.quotient_det_squared for s in d.dual[1:]],[F(3,11),F(1,3)])
        self.assertEqual(determinant(d.gram)*determinant(d.dual_gram),1)

    def test_orthogonal_tied_blocks_reverse(self):
        d=orthogonal_dual()
        self.assertTrue(d.verify())
        self.assertEqual([s.rank for s in d.primal],[0,1,3,4])
        self.assertEqual([s.rank for s in d.dual],[0,1,3,4])
        self.assertEqual([s.quotient_det_squared for s in d.dual[1:]],
                         [F(1,16),F(1,16),F(1)])
        self.assertEqual(d.annihilator_bases[1],((0,0,0,1),))
        # Asymmetric block sizes make reversal visible in the ranks too.
        e=dual_filtration(((1,0,0),(0,1,0),(0,0,9)))
        self.assertEqual([s.rank for s in e.primal],[0,2,3])
        self.assertEqual([s.rank for s in e.dual],[0,1,3])

    def test_dual_replay_requires_complete_canonical_exact_witnesses(self):
        d=nonorthogonal_dual()
        self.assertTrue(d.verify())
        self.assertFalse(replace(d,annihilator_bases=()).verify())
        self.assertFalse(replace(d,annihilator_bases=d.annihilator_bases[:-1]).verify())
        self.assertFalse(replace(d,annihilator_bases=list(d.annihilator_bases)).verify())
        bad=replace(d.primal[1],quotient_rank=True)
        self.assertFalse(replace(d,primal=(d.primal[0],bad,d.primal[-1])).verify())
        # Drop the genuine proper stage from both flags and adjust the
        # total determinant ledger: reciprocity alone is not canonicality.
        p=replace(d.primal[-1],quotient_rank=2,
                  quotient_det_squared=d.primal[-1].det_squared)
        q=replace(d.dual[-1],quotient_rank=2,
                  quotient_det_squared=d.dual[-1].det_squared)
        self.assertFalse(replace(d,primal=(d.primal[0],p),dual=(d.dual[0],q),
                                 annihilator_bases=((),d.annihilator_bases[-1])).verify())

    def test_uniform_rational_rescaling(self):
        a=rational_filtration(((5,7),(7,12)))
        b=rational_filtration(((F(5,3),F(7,3)),(F(7,3),4)))
        self.assertEqual([s.basis for s in a],[s.basis for s in b])
        for x,y in zip(a,b):
            self.assertEqual(y.det_squared,x.det_squared/3**x.rank)
        with self.assertRaises(ValueError):
            rational_filtration(((1.0,0),(0,1)))
        with self.assertRaises(ValueError):
            inverse(((1,2),(2,4)))

    def test_many_small_rank_two_duals(self):
        count=0
        for a,b,c in product(range(1,7),range(-4,5),range(1,7)):
            if a*c>b*b:
                d=dual_filtration(((a,b),(b,c)))
                self.assertTrue(d.verify())
                count+=1
        self.assertGreater(count,100)

    def test_oblique_decompositions(self):
        s=oblique_split()
        self.assertEqual(s.complement_norm,2)
        self.assertEqual(s.quotient_norm,F(3,2))
        self.assertEqual(s.first_norm*s.quotient_norm,determinant(s.gram))
        self.assertEqual([x.rank for x in s.stages],[0,2])
        self.assertLess(s.quotient_norm,s.first_norm)
        basis,g,t=adapted_oblique_split()
        self.assertEqual(abs(determinant(basis)),1)
        self.assertEqual(g,((3,1),(1,4)))
        self.assertEqual(t.complement_norm,4)
        self.assertEqual(t.quotient_norm,F(11,3))
        self.assertGreater(t.quotient_norm,t.first_norm)
        self.assertEqual([x.rank for x in t.stages],[0,1,2])

    def test_annihilator_diamond_and_boundary(self):
        d=dual_diamond()
        self.assertTrue(d.verify())
        self.assertEqual(d.annihilators["Ad"],{2,3,4})
        self.assertEqual(d.annihilators["Bd"],{4})
        self.assertTrue(d.reversed_from(d.primal.compact*d.primal.O,d.O*d.compact))
        self.assertFalse(d.check_inclusions(d.C("Ad")*d.C("Bd")))
        # Reversal of arbitrary literal expressions is not a law:
        # transpose of I*O has no boundary; O*I exposes an identity.
        self.assertFalse((d.I*d.O).sinks)
        self.assertTrue((d.O*d.I).sources)
        for mode in ("plain","intersection","lattice"):
            r=saturate(d.expanded,mode=mode,max_rounds=3)
            self.assertTrue(r.verify())
            self.assertTrue(d.check_inclusions(r.expression))
            self.assertTrue(d.reversed_from(d.primal.compact,r.expression))
            self.assertEqual(r.cost,8)


if __name__=="__main__":
    unittest.main()
