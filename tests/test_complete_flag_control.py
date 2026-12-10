from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest

from sympy import Matrix

from lattice_filtration_equations.agreement_filtration import reversal_example
from lattice_filtration_equations.complete_flag_control import (
    classify_sublattice, control_complete_flag, controlled_agreement_flag,
    count_at_index, optimal_diagonal, worked_example,
)
from lattice_filtration_equations.coupled_examples import units
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import Lattice, TransformationDiagram


def exhaustive(lattice,basis,m):
    """Enumerate actual rank-three HNFs and compute determinant ratios directly."""
    g = Matrix(basis)*Matrix(lattice.gram)*Matrix(basis).T
    count = 0
    for a in range(1,m+1):
        for b in range(1,m//a+1):
            if m%(a*b):
                continue
            c = m//(a*b)
            for x,y,z in product(range(a),range(a),range(b)):
                h = Matrix([[a,x,y],[0,b,z],[0,0,c]])
                k = h.T*g*h
                d1,d2,d3 = k[0,0],k[:2,:2].det(),k.det()
                if d1*d1<d2 and d2*d2<d3*d1:
                    count += 1
    return count


class CompleteFlagTests(unittest.TestCase):
    def test_oblique_global_optimum(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.lengths,(4,1,1))
        self.assertEqual(c.diagonal,(1,3,4))
        self.assertEqual(c.scaled_lengths,(4,9,16))
        self.assertEqual(c.index,12)
        self.assertEqual(c.minimum_count,3)
        for m in range(1,13):
            expected = exhaustive(c.lattice,c.basis,m)
            self.assertEqual(count_at_index(c.lattice,c.basis,m),expected)
            self.assertEqual(expected,3 if m==12 else 0)

    def test_non_diagonal_minimizers(self):
        c = worked_example()
        for z in range(3):
            h = ((1,0,0),(0,3,z),(0,0,4))
            actual,q,ok = classify_sublattice(c.lattice,c.basis,h)
            self.assertEqual(actual,h)
            self.assertEqual(q,c.scaled_lengths)
            self.assertTrue(ok)
        h = ((1,0,0),(0,2,1),(0,0,6))
        self.assertFalse(classify_sublattice(c.lattice,c.basis,h)[2])

    def test_chart_invariance_and_rational_metric(self):
        g = ((F(4,7),F(2,7),0),(F(2,7),F(2,7),F(1,7)),(0,F(1,7),F(2,7)))
        l = Lattice("rational",g)
        a = control_complete_flag(l,units(3))
        b = control_complete_flag(l,((1,0,0),(2,-1,0),(7,3,1)))
        self.assertEqual(a.lengths,b.lengths)
        self.assertEqual(a.diagonal,b.diagonal)
        for m in (1,12,16,24):
            self.assertEqual(count_at_index(l,b.basis,m),exhaustive(l,b.basis,m))
        self.assertEqual(a.index,12)
        self.assertEqual(a.minimum_count,b.minimum_count)

    def test_rank_four_and_boundary(self):
        l = Lattice("cube",units(4))
        c = control_complete_flag(l,units(4))
        self.assertTrue(c.verify())
        self.assertEqual(c.diagonal,(1,2,3,4))
        self.assertEqual((c.index,c.minimum_count),(24,12))
        self.assertEqual(count_at_index(l,c.basis,24),12)
        self.assertEqual(optimal_diagonal((4,1)),(1,3))
        self.assertEqual(optimal_diagonal((1,4,9)),(1,1,1))
        self.assertEqual(control_complete_flag(Lattice("line",((1,),)),((1,),)).index,1)
        with self.assertRaises(ValueError):
            count_at_index(l,c.basis,24,max_states=1)
        for a in ((),(0,1),(True,1),(1.0,2)):
            with self.assertRaises(ValueError):
                optimal_diagonal(a)
        with self.assertRaises(ValueError):
            control_complete_flag(l,((2,0,0,0),)+units(4)[1:])
        self.assertFalse(replace(c,diagonal=(1,2,3,5)).verify())
        self.assertFalse(replace(c,diagonal=(1,2,True,4)).verify())

    def test_fixed_index_suffix_state_reuse(self):
        # Every index-12 sublattice realizes the strictly separated flag.
        # The independent prime-power count is [7 choose 2]_2 [6 choose 1]_3.
        n,m = 6,12
        g = tuple(tuple(145**i if i==j else 0 for j in range(n))
                  for i in range(n))
        l = Lattice("separated",g)
        expected = ((2**(n+1)-1)*(2**n-1)//3)*((3**n-1)//2)
        self.assertEqual(expected,970788)
        self.assertEqual(count_at_index(l,units(n),m,max_states=85),expected)
        with self.assertRaisesRegex(ValueError,"budget"):
            count_at_index(l,units(n),m,max_states=84)

    def test_actual_guarded_transformations(self):
        d = reversal_example((4,1,1,9),(0,0,0,1))
        basis = tuple(d.kernel.coordinates(v) for v in units(4)[:3])
        c,a = controlled_agreement_flag(d,basis)
        self.assertTrue(c.verify() and a.verify())
        self.assertEqual(a.indices,(12,12,12))
        entry = a.kernel_inclusion.then(d.inclusion)
        self.assertTrue(prove_equal(*d.composition.restricted_expressions(entry)))
        diag = TransformationDiagram((entry,d.composition.replacement,a.restricted_kernel))
        C,I = diag.C,diag.I
        x,y,z = entry.source.name,entry.target.name,a.restricted_kernel.target.name
        self.assertTrue(diag.verify_rewrite(C(x)*C(y)*C(z)+C(x)*C(z),
                                           C(x)*(C(y)+I)*C(z)))


if __name__ == "__main__":
    unittest.main()
