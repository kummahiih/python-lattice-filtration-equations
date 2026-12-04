"""Public factored-metric lemmas on data beyond the D/E fixture shapes."""
from fractions import Fraction
import unittest

from lattice_filtration_equations.factored_metric import (
    ProjectedMetric, certify_factor_split, orthogonal_block_invariants,
    spd_determinant, weighted_dot,
)


class TestFactoredMetric(unittest.TestCase):
    def test_exact_split_checks_signed_cross_terms(self):
        rows = {
            "a": {"x":2,"y":1},
            "b": {"x":1,"y":-2},
            "c": {"z":3},
            "d": {"z":1}
        }
        part = (("a",),("b",),("c","d"))
        proof = certify_factor_split(rows,part)
        self.assertEqual((proof.blocks,proof.rank,proof.cross_pairs_checked),(part,4,1))
        self.assertEqual(weighted_dot(rows["a"],rows["b"]),0)
        rows["b"]["y"]=2
        with self.assertRaisesRegex(ValueError,"nonzero cross term"):
            certify_factor_split(rows,part)
        with self.assertRaisesRegex(ValueError,"partition"):
            certify_factor_split(rows,(("a","b"),("c","c")))

    def test_block_product_and_dual(self):
        result = orthogonal_block_invariants(((((3,1),(1,3)),4),(((2,),),2)))
        self.assertEqual(result.rank,10)
        self.assertEqual(result.gram_determinant,16384)
        self.assertEqual(result.covolume_squared,16384)
        self.assertEqual(result.dual_gram_determinant,Fraction(1,16384))
        self.assertEqual(spd_determinant(()),1)
        with self.assertRaisesRegex(ValueError,"symmetric"):
            spd_determinant(((1,1),(0,1)))
        with self.assertRaisesRegex(ValueError,"positive"):
            spd_determinant(((1,2),(2,1)))

    def test_quotient_is_lazy_and_exact(self):
        leads=[]
        data={frozenset(("u",)):3, frozenset(("v",)):2,
              frozenset(("u","v")):1}
        def entry(i,j):
            leads.append((i,j))
            return data[frozenset((i,j))]
        q,p = ProjectedMetric(entry).project_away("u")
        self.assertEqual(p,3)
        self.assertEqual(leads,[("u","u")])
        self.assertEqual(q.restrict(("v",)),((Fraction(5,3),),))
        self.assertEqual(len(leads),3)
        with self.assertRaisesRegex(ValueError,"eliminated row"):
            q.entry("u","v")

    def test_no_inexact_weights(self):
        with self.assertRaises(TypeError):
            certify_factor_split({"a":{"x":1.0}},(("a",),))
