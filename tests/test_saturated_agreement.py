from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.saturated_agreement import (
    integral_kernel, saturated_agreement_domain,
)
from lattice_filtration_equations.composed_block_guards import (
    maximal_block_domain, worked_example,
)
from lattice_filtration_equations.guarded_composition import compose_guarded
from lattice_filtration_equations.block_union_guards import (
    BlockCandidate, certify_block_guard,
)
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, TransformationDiagram, identity_matrix,
)


class IntegralKernelTests(unittest.TestCase):
    def check_points(self, rows, n, bound=2):
        k = integral_kernel(rows, n)
        self.assertTrue(k.verify())
        self.assertEqual(k.rank, n-(Matrix(rows).rank() if rows else 0))
        for x in product(range(-bound, bound+1), repeat=n):
            member = all(sum(a*b for a,b in zip(row,x)) == 0 for row in rows)
            if member:
                z = k.coordinates(x)
                self.assertEqual(tuple(sum(a*b for a,b in zip(row,z))
                                       for row in k.columns), x)
            else:
                with self.assertRaises(ValueError):
                    k.coordinates(x)
        return k

    def test_denominator_clearing_is_not_saturation(self):
        # Rational nullspace vectors (-1/2,1,0), (-1/2,0,1).
        # Clearing them separately misses (-1,1,1).
        k = self.check_points(((2,1,1),), 3)
        self.assertEqual(k.rank, 2)
        self.assertEqual(len(k.coordinates((-1,1,1))), 2)
        bad = ((-1,-1,0),(2,0,1),(0,2,0))
        self.assertFalse(replace(k,basis=bad).verify())

    def test_zero_full_and_dependent(self):
        self.assertEqual(self.check_points((), 2).rank, 2)
        self.assertEqual(self.check_points(((0,0),(0,0)), 2).rank, 2)
        self.assertEqual(self.check_points(((2,0),(0,-3)), 2).rank, 0)
        self.assertEqual(self.check_points(((0,0,0),(2,-4,6),(-1,2,-3)),3).rank,2)

    def test_small_exhaustive_rows(self):
        for row in product((-2,-1,0,1,2), repeat=3):
            k = integral_kernel((row,),3)
            self.assertTrue(k.verify())
            for x in product((-1,0,1), repeat=3):
                if sum(a*b for a,b in zip(row,x)) == 0:
                    z = k.coordinates(x)
                    self.assertEqual(tuple(sum(a*b for a,b in zip(r,z))
                                           for r in k.columns),x)

    def test_invalid_certificates(self):
        k = integral_kernel(((1,1,0),),3)
        self.assertFalse(replace(k,rank=1).verify())
        self.assertFalse(replace(k,rank=True).verify())
        self.assertFalse(replace(k,rows=((1.,1,0),)).verify())
        self.assertFalse(replace(k,basis=identity_matrix(3)).verify())
        with self.assertRaises(ValueError):
            integral_kernel(((F(1,2),0),),2)
        with self.assertRaises(ValueError):
            integral_kernel(((True,0),),2)
        with self.assertRaises(ValueError):
            integral_kernel(((1,),),2)

    def test_composed_guard_and_diagram(self):
        c = worked_example()
        d = saturated_agreement_domain(c)
        self.assertTrue(d.verify())
        self.assertEqual((maximal_block_domain(c).rank,d.rank),(1,2))
        self.assertEqual(d.inclusion.source.det_squared,8)
        self.assertTrue(d.inclusion.is_isometric_embedding)
        self.assertEqual(len(d.kernel.coordinates((1,-1,0,0))),2)
        self.assertEqual(len(d.kernel.coordinates((0,0,1,0))),2)
        self.assertTrue(prove_equal(*c.restricted_expressions(d.inclusion)))
        self.assertNotEqual(c.reference,c.replacement.matrix)
        j = d.inclusion
        diag = TransformationDiagram((j,c.replacement,d.restricted_map()))
        C,I = diag.C,diag.I
        a,b,t = j.source.name,j.target.name,c.replacement.target.name
        self.assertTrue(diag.verify_rewrite(C(a)*C(b)*C(t)+C(a)*C(t),
                                            C(a)*(C(b)+I)*C(t)))
        self.assertFalse(replace(d,inclusion=None).verify())

    def test_empty_and_full_composed(self):
        c = worked_example()
        a,b = c.steps
        middle = a.candidate.replacement.target
        target = b.candidate.replacement.target
        other = certify_block_guard(identity_matrix(4),
                    BlockCandidate((3,),LatticeMap(middle,target,identity_matrix(4))),
                    norm_squared_bound=1)
        empty = saturated_agreement_domain(compose_guarded(a,other))
        self.assertTrue(empty.verify())
        self.assertEqual(empty.rank,0)
        self.assertIsNone(empty.inclusion)
        with self.assertRaises(ValueError):
            empty.restricted_map()
        entry = LatticeMap(Lattice("P",((4,),)),middle,((0,),(0,),(1,),(0,)))
        full = saturated_agreement_domain(compose_guarded(entry,b))
        self.assertTrue(full.verify())
        self.assertEqual(full.rank,1)
        self.assertTrue(full.inclusion.is_isometric_embedding)


if __name__ == "__main__":
    unittest.main()
