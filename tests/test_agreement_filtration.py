from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.agreement_filtration import (
    agreement_filtration, compare_inherited, reversal_example,
)
from lattice_filtration_equations.composed_block_guards import worked_example
from lattice_filtration_equations.saturated_agreement import saturated_agreement_domain
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, matmul, transpose, TransformationDiagram,
)


class AgreementFiltrationTests(unittest.TestCase):
    def test_original_mixed_direction(self):
        domain = saturated_agreement_domain(worked_example())
        f = agreement_filtration(domain)
        self.assertTrue(f.verify())
        self.assertEqual(f.ranks,(0,1,2))
        self.assertEqual(tuple(s.quotient_det_squared for s in f.stages),(2,4))
        c = compare_inherited(f)
        self.assertTrue(c.verify())
        self.assertEqual(tuple(s.rank for s in c.stages),(0,1,2,2))
        self.assertEqual(tuple(s.intrinsic_index for s in c.stages),(0,1,2,2))
        self.assertEqual(Matrix(f.stages[0].ambient_entry.matrix).row_join(
                         Matrix([1,-1,0,0])).rank(),1)

    def test_inherited_order_reverses(self):
        f = agreement_filtration(reversal_example())
        c = compare_inherited(f)
        self.assertTrue(f.verify() and c.verify())
        self.assertEqual(f.ranks,(0,1,2))
        self.assertEqual(tuple(s.quotient_det_squared for s in f.stages),(9,13))
        self.assertEqual(tuple(s.rank for s in c.stages),(0,0,1,2))
        self.assertEqual(tuple(s.intrinsic_index for s in c.stages),(0,0,None,2))
        # Compare actual lines, not merely their identical rank.
        j = Matrix(f.domain.inclusion.matrix)
        inherited = j*Matrix(c.stages[2].kernel.columns)
        intrinsic = Matrix(f.stages[0].ambient_entry.matrix)
        self.assertEqual(inherited.row_join(Matrix([-3,1,0])).rank(),1)
        self.assertEqual(intrinsic.row_join(Matrix([0,0,1])).rank(),1)
        self.assertEqual(inherited.row_join(intrinsic).rank(),2)
        self.assertEqual((inherited.T*Matrix.diag(1,4,9)*inherited)[0],13)
        self.assertEqual((intrinsic.T*Matrix.diag(1,4,9)*intrinsic)[0],9)
        for stage in c.stages:
            for x in product(range(-2,3), repeat=2):
                v = j*Matrix(x)
                inside = all(v[i]==0 for i in range(stage.ambient_rank,3))
                if inside:
                    z = stage.kernel.coordinates(x)
                    self.assertEqual(tuple(sum(a*b for a,b in zip(row,z))
                                     for row in stage.kernel.columns),x)
                else:
                    with self.assertRaises(ValueError):
                        stage.kernel.coordinates(x)

    def test_tied_kernel_and_unsupported_chart(self):
        f = agreement_filtration(reversal_example((1,1,2),(1,1,0)))
        self.assertEqual(f.ranks,(0,2))
        self.assertEqual(f.stages[0].quotient_det_squared,4)
        self.assertTrue(f.verify())
        self.assertEqual(tuple(s.intrinsic_index for s in compare_inherited(f).stages),
                         (0,None,1))
        with self.assertRaises(NotImplementedError):
            agreement_filtration(reversal_example((1,4,9,16),(1,1,1,1)))

    def test_nonorthogonal_rechart_and_restricted_maps(self):
        d = reversal_example()
        # A unimodular shear of the kernel basis must preserve the intrinsic
        # ambient sublattices, although their coefficient charts change.
        u = ((1,1),(0,1))
        cols = matmul(d.kernel.columns,u)
        b = tuple(tuple(int(x) for x in row)+old[d.rank:]
                  for row,old in zip(cols,d.kernel.basis))
        k = replace(d.kernel,basis=b)
        g = matmul(transpose(cols),matmul(d.inclusion.target.gram,cols))
        new = replace(d,kernel=k,inclusion=LatticeMap(Lattice("Knew",g),
                                                      d.inclusion.target,cols))
        self.assertTrue(new.verify())
        f = agreement_filtration(new)
        original = agreement_filtration(d)
        self.assertTrue(f.verify())
        self.assertEqual(tuple(s.quotient_det_squared for s in f.stages),(9,13))
        self.assertEqual(Matrix(f.stages[0].ambient_entry.matrix).row_join(
                         Matrix(original.stages[0].ambient_entry.matrix)).rank(),1)
        for i,s in enumerate(f.stages,1):
            self.assertEqual(f.stage_map(i),s.restricted)
            self.assertTrue(prove_equal(*new.composition.restricted_expressions(s.ambient_entry)))
            diagram = TransformationDiagram((s.ambient_entry,new.composition.replacement,
                                               s.restricted))
            C,I = diagram.C,diagram.I
            a,b,t = s.ambient_entry.source.name,s.ambient_entry.target.name,s.restricted.target.name
            self.assertTrue(diagram.verify_rewrite(C(a)*C(b)*C(t)+C(a)*C(t),
                                                   C(a)*(C(b)+I)*C(t)))
        self.assertFalse(replace(f,stages=f.stages[::-1]).verify())
        self.assertFalse(replace(f,stages=(replace(f.stages[0],quotient_rank=True),
                                          f.stages[1])).verify())
        with self.assertRaises(ValueError):
            f.stage_map(0)
        c = compare_inherited(f)
        self.assertFalse(replace(c,stages=c.stages[:2]+(
            replace(c.stages[2],intrinsic_index=1),)+c.stages[3:]).verify())

    def test_zero_and_full(self):
        zero = agreement_filtration(reversal_example((1,),(1,)))
        self.assertTrue(zero.verify())
        self.assertEqual(zero.ranks,(0,))
        with self.assertRaises(ValueError):
            compare_inherited(zero)
        full = agreement_filtration(reversal_example((1,4),(0,0)))
        self.assertTrue(full.verify())
        self.assertEqual(full.ranks,(0,1,2))
        self.assertEqual(tuple(s.intrinsic_index for s in compare_inherited(full).stages),
                         (0,1,2))


if __name__ == "__main__":
    unittest.main()
