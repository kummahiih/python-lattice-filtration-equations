from dataclasses import replace
from fractions import Fraction as F
from math import gcd
import unittest

from lattice_filtration_equations.agreement_minima import tilted_example
from lattice_filtration_equations.arithmetic_flag_control import (
    control_direction, controlled_agreement, direction_count, index_distribution,
    minimum_index,
)
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import (
    Lattice, matmul, transpose, TransformationDiagram,
)


def reference_distribution(lattice,m):
    """Enumerate all column HNFs in the original chart, solve their flags.

    This does not use the prescribed-direction formula or a line-adapted
    basis. The Gauss/diagonal canonical solver identifies each stage.
    """
    counts,stable = {},0
    for a in range(1,m+1):
        if m%a:
            continue
        for b in range(a):
            h = ((a,b),(0,m//a))
            gram = matmul(transpose(h),matmul(lattice.gram,h))
            flag = rational_filtration(gram)
            if len(flag)==2:
                stable += 1
                continue
            x,y = (int(row[0]) for row in matmul(h,transpose(flag[1].basis)))
            d = gcd(x,y)
            v = (x//d,y//d)
            if next(t for t in v if t)<0:
                v = tuple(-t for t in v)
            counts[v] = counts.get(v,0)+1
    return tuple(sorted(counts.items())),stable


class ArithmeticFlagControlTests(unittest.TestCase):
    def test_strict_threshold_and_minimality(self):
        l = Lattice("square",((1,0),(0,1)))
        self.assertEqual(minimum_index(l,(1,0)),2)
        self.assertEqual(minimum_index(l,(1,1)),3)
        for v in ((1,0),(1,1),(2,1),(-1,2)):
            c = control_direction(l,v)
            self.assertTrue(c.verify())
            for m in range(1,c.index):
                self.assertEqual(direction_count(l,v,m),0)
            self.assertEqual(direction_count(l,v,c.index),1)
            self.assertEqual(dict(reference_distribution(l,c.index)[0])[c.direction],1)
        self.assertFalse(replace(c,index=True).verify())
        self.assertFalse(replace(c,direction=(2,0)).verify())
        for v in ((0,0),(2,2),(1.,1),(True,0),(1,)):
            with self.assertRaises(ValueError):
                minimum_index(l,v)

    def test_composite_and_prime_neighbors(self):
        l = Lattice("square",((1,0),(0,1)))
        self.assertEqual(direction_count(l,(1,0),6),3)
        self.assertEqual(index_distribution(l,2),((((0,1),1),((1,0),1)),1))
        self.assertEqual(index_distribution(l,3),(
            (((0,1),1),((1,-1),1),((1,0),1),((1,1),1)),0))
        thin = Lattice("thin",((1,0),(0,100)))
        self.assertEqual(index_distribution(thin,3),((((1,0),4),),0))
        boundary = Lattice("boundary",((1,0),(0,9)))
        self.assertEqual(index_distribution(boundary,3),((((1,0),1),),3))
        with self.assertRaises(ValueError):
            index_distribution(l,3,max_candidates=1)

    def test_against_complete_hnf_enumeration(self):
        for gram in (((1,0),(0,1)),((6,3),(3,7)),((1,0),(0,100)),
                     ((F(2,3),F(-1,3)),(F(-1,3),F(4,3))),
                     ((2,3),(3,5))):
            l = Lattice("L",gram)
            for m in range(1,11):
                self.assertEqual(index_distribution(l,m),
                                 reference_distribution(l,m),(gram,m))

    def test_rational_metric_scaling(self):
        g = ((6,3),(3,7))
        a = Lattice("A",g)
        b = Lattice("B",tuple(tuple(F(x,11) for x in row) for row in g))
        for v in ((1,0),(1,1),(-2,1)):
            self.assertEqual(minimum_index(a,v),minimum_index(b,v))
        self.assertEqual(index_distribution(a,6),index_distribution(b,6))

    def test_actual_agreement_restriction(self):
        d = tilted_example().domain
        c,a = controlled_agreement(d,(1,1))
        self.assertTrue(c.verify() and a.verify())
        self.assertEqual(a.indices,(c.index,)*3)
        entry = a.kernel_inclusion.then(d.inclusion)
        self.assertTrue(prove_equal(*d.composition.restricted_expressions(entry)))
        diag = TransformationDiagram((entry,d.composition.replacement,
                                        a.restricted_kernel))
        C,I = diag.C,diag.I
        x,y,z = entry.source.name,entry.target.name,a.restricted_kernel.target.name
        self.assertTrue(diag.verify_rewrite(C(x)*C(y)*C(z)+C(x)*C(z),
                                           C(x)*(C(y)+I)*C(z)))

    def test_already_canonical(self):
        l = Lattice("thin",((1,0),(0,9)))
        c = control_direction(l,(1,0))
        self.assertTrue(c.verify())
        self.assertEqual(c.index,1)
        self.assertEqual(c.congruence.conditions,())


if __name__ == "__main__":
    unittest.main()
