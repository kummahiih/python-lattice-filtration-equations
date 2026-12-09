from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import isqrt
import unittest

from sympy import Matrix

from lattice_filtration_equations.agreement_filtration import reversal_example
from lattice_filtration_equations.arithmetic_flag_control import index_distribution
from lattice_filtration_equations.coupled_examples import units
from lattice_filtration_equations.partial_flag_control import (
    control_partial_flag, controlled_partial_agreement, partial_count_at_index,
    semistable_count, volume_lower_bound, worked_example,
)
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import Lattice, TransformationDiagram


def direct_semistability(g):
    """Check all potentially destabilizing vectors using dual box bounds."""
    d = g.det()
    # An integer upper bound for sqrt(d), avoiding floating-point roots.
    upper = isqrt(int(d))+1
    inv = g.inv()
    bounds = [isqrt(int(upper*inv[i,i])) for i in range(2)]
    for x in product(*(range(-r,r+1) for r in bounds)):
        if any(x):
            v = Matrix(x)
            norm = (v.T*g*v)[0]
            if norm*norm<d:
                return False
    return True


def exhaustive(lattice,basis,m):
    """Independent enumeration of full rank-three HNFs and projected metrics."""
    b = Matrix(basis)
    g = b*Matrix(lattice.gram)*b.T
    count = 0
    for k in range(1,m+1):
        for d in range(1,m//k+1):
            if m%(k*d):
                continue
            f = m//(k*d)
            for x,y,z in product(range(k),range(k),range(d)):
                h = Matrix([[k,x,y],[0,d,z],[0,0,f]])
                gram = h.T*g*h
                a = gram[0,0]
                plane = gram[1:,1:]-gram[1:,:1]*gram[:1,1:]/a
                if a*a<plane.det() and direct_semistability(plane):
                    count += 1
    return count


class PartialFlagTests(unittest.TestCase):
    def test_strict_volume_bound_is_not_sufficient(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual((c.lower_bound,c.index,c.minimum_count),(3,4,1))
        self.assertEqual(c.quotient_hnf,((4,2),(0,1)))
        self.assertEqual(c.flag.quotients[1].gram,((16,8),(8,8)))
        self.assertTrue(c.flag.canonical)
        self.assertEqual([partial_count_at_index(c.lattice,c.basis,m)
                          for m in range(1,5)],[0,0,0,1])
        with self.assertRaises(ValueError):
            control_partial_flag(c.lattice,c.basis,max_index=3)
        with self.assertRaises(ValueError):
            control_partial_flag(c.lattice,c.basis,max_candidates=1)

    def test_independent_full_hnf_counts(self):
        for gram in (((4,2,0),(2,2,0),(0,0,4)),
                     ((1,0,0),(0,1,0),(0,0,1)),
                     ((F(1,2),0,0),(0,F(3,2),F(1,2)),(0,F(1,2),2))):
            l = Lattice("L",gram)
            for m in range(1,9):
                self.assertEqual(partial_count_at_index(l,units(3),m),
                                 exhaustive(l,units(3),m),(gram,m))

    def test_planar_count_matches_direction_formula(self):
        for g in (((1,0),(0,4)),((6,3),(3,7)),((1,0),(0,9))):
            l = Lattice("Q",g)
            for m in range(1,11):
                self.assertEqual(semistable_count(l,m),index_distribution(l,m)[1])

    def test_chart_invariance_and_invalid_certificates(self):
        c = worked_example()
        b = ((-1,0,0),(3,1,0),(2,2,-1))
        other = control_partial_flag(c.lattice,b)
        self.assertTrue(other.verify())
        self.assertEqual((other.index,other.minimum_count),(4,1))
        for m in range(1,9):
            self.assertEqual(partial_count_at_index(c.lattice,b,m),
                             partial_count_at_index(c.lattice,c.basis,m))
        self.assertFalse(replace(c,index=3).verify())
        self.assertFalse(replace(c,minimum_count=True).verify())
        self.assertFalse(replace(c,quotient_hnf=((4,0),(0,1))).verify())
        for a,D in ((0,1),(1,0),(True,1),(1.0,2)):
            with self.assertRaises(ValueError):
                volume_lower_bound(a,D)
        self.assertEqual(volume_lower_bound(4,4),3)

    def test_preserving_guarded_agreement(self):
        d = reversal_example((4,1,4,9),(0,0,0,1))
        b = tuple(d.kernel.coordinates(v) for v in units(4)[:3])
        c,a = controlled_partial_agreement(d,b)
        self.assertTrue(c.verify() and a.verify())
        self.assertEqual(a.indices,(4,4,4))
        entry = a.kernel_inclusion.then(d.inclusion)
        self.assertTrue(prove_equal(*d.composition.restricted_expressions(entry)))
        diag = TransformationDiagram((entry,d.composition.replacement,
                                        a.restricted_kernel))
        C,I = diag.C,diag.I
        x,y,z = entry.source.name,entry.target.name,a.restricted_kernel.target.name
        self.assertTrue(diag.verify_rewrite(C(x)*C(y)*C(z)+C(x)*C(z),
                                           C(x)*(C(y)+I)*C(z)))


if __name__ == "__main__":
    unittest.main()
