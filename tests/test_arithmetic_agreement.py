from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.agreement_minima import tilted_example, agreement_minima
from lattice_filtration_equations.arithmetic_agreement import (
    arithmetic_agreement, congruence_kernel, worked_example,
)
from lattice_filtration_equations.euclidean_minima import successive_minima
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, matmul, transpose, TransformationDiagram,
)


class ArithmeticAgreementTests(unittest.TestCase):
    def test_complete_congruences(self):
        l = Lattice("L",((2,1),(1,3)))
        c = congruence_kernel(l,((2,(1,1)),(3,(1,0)),(2,(3,-1))))
        self.assertTrue(c.verify())
        self.assertEqual(c.index,6)
        for x in product(range(-4,5),repeat=2):
            expected = (x[0]+x[1])%2 == 0 and x[0]%3 == 0
            self.assertEqual(c.level.label(x)==(0,0),expected)
            if expected:
                slack = tuple(sum(a*b for a,b in zip(row,x))//m
                              for m,row in c.conditions)
                z = c.lifted.coordinates(x+slack)
                self.assertEqual(tuple(sum(a*b for a,b in zip(row,z))
                                       for row in c.lifted.columns),x+slack)
        self.assertFalse(replace(c,ledger=replace(c.ledger,value=F(5))).verify())
        self.assertFalse(replace(c,conditions=((2,(True,1)),)).verify())
        self.assertFalse(replace(c,level=congruence_kernel(l,()).level).verify())
        for bad in (((1,(1,0)),),((2,(1.,0)),),((2,(1,)),),
                    ((2,(True,0)),),((10**8+1,(1,0)),)):
            with self.assertRaises(ValueError):
                congruence_kernel(l,bad)

    def test_parity_changes_geometry(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.indices,(2,2,2))
        self.assertEqual(c.domain.inclusion.source.det_squared,33)
        self.assertEqual(c.kernel_inclusion.source.det_squared,132)
        self.assertEqual(c.stage_inclusion.source.det_squared,24)
        flag = c.canonical_after()
        self.assertEqual(tuple(s.rank for s in flag),(0,1,2))
        self.assertEqual(tuple(s.quotient_det_squared for s in flag[1:]),(7,F(132,7)))
        minima = successive_minima(c.kernel_inclusion.source)
        self.assertTrue(minima.verify())
        self.assertEqual(minima.squared_minima,(7,19))
        new_line = Matrix(c.kernel_inclusion.then(c.domain.inclusion).matrix)*Matrix(flag[1].basis).T
        old_line = Matrix(c.stage_inclusion.then(c.entry).then(c.domain.inclusion).matrix)
        self.assertEqual(new_line.row_join(Matrix([0,1,-1])).rank(),1)
        self.assertEqual(old_line.row_join(Matrix([1,-1,0])).rank(),1)
        self.assertEqual(new_line.row_join(old_line).rank(),2)
        self.assertNotEqual(c.domain.composition.reference,c.domain.composition.replacement.matrix)

    def test_quotient_labels_and_divisibility(self):
        m = agreement_minima(tilted_example())
        conditions = ((2,(1,0,0)),(2,(0,1,0)),(3,(1,1,1)))
        c = arithmetic_agreement(m.flag.domain,conditions,entry=m.stages[0].inclusion)
        self.assertTrue(c.verify())
        self.assertEqual(c.indices,(12,4,2))
        images = [c.label_image(x) for x in c.stage.level.representatives()]
        self.assertEqual(len({x for x,_ in images}),c.stage.index)
        self.assertEqual(len({y for _,y in images}),c.stage.index)
        j = Matrix(c.domain.inclusion.matrix)
        for x in product(range(-3,4),repeat=2):
            v = j*Matrix(x)
            expected = all(sum(a*b for a,b in zip(row,v))%p==0
                           for p,row in conditions)
            self.assertEqual(c.kernel.level.label(x)==(0,0),expected)
        for x in range(-4,5):
            self.assertEqual(c.label_image((x,)),c.label_image((x+2,)))
        self.assertFalse(replace(c,stage=c.kernel).verify())

    def test_trivial_conditions_and_nonsaturated_entry(self):
        d = tilted_example().domain
        c = arithmetic_agreement(d,())
        self.assertTrue(c.verify())
        self.assertEqual(c.indices,(1,1,1))
        self.assertEqual(c.kernel_inclusion.source.det_squared,33)
        t = arithmetic_agreement(d,((3,(1,1,1)),))
        self.assertEqual(t.indices,(3,1,1))
        s = LatticeMap(Lattice("bad",((4*d.inclusion.source.gram[0][0],),)),
                       d.inclusion.source,((2,),(0,)))
        with self.assertRaises(ValueError):
            arithmetic_agreement(d,(),entry=s)

    def test_actual_restricted_rewrite(self):
        c = worked_example()
        entry = c.stage_inclusion.then(c.entry).then(c.domain.inclusion)
        composition = c.domain.composition
        self.assertTrue(prove_equal(*composition.restricted_expressions(entry)))
        diag = TransformationDiagram((entry,composition.replacement,c.restricted_stage))
        C,I = diag.C,diag.I
        a,b,t = entry.source.name,entry.target.name,c.restricted_stage.target.name
        self.assertTrue(diag.verify_rewrite(C(a)*C(b)*C(t)+C(a)*C(t),
                                            C(a)*(C(b)+I)*C(t)))
        self.assertEqual(c.stage_into_kernel.then(c.restricted_kernel),c.restricted_stage)

    def test_unimodular_rechart(self):
        d = tilted_example().domain
        original = arithmetic_agreement(d,((2,(1,0,0)),))
        u = ((1,1),(0,1))
        cols = matmul(d.kernel.columns,u)
        b = tuple(tuple(int(x) for x in row)+old[d.rank:]
                  for row,old in zip(cols,d.kernel.basis))
        k = replace(d.kernel,basis=b)
        g = matmul(transpose(cols),matmul(d.inclusion.target.gram,cols))
        new = replace(d,kernel=k,inclusion=LatticeMap(Lattice("Knew",g),
                                                      d.inclusion.target,cols))
        self.assertTrue(new.verify())
        other = arithmetic_agreement(new,((2,(1,0,0)),))
        self.assertTrue(other.verify())
        self.assertEqual(original.indices,other.indices)
        a = Matrix(original.kernel_inclusion.then(d.inclusion).matrix)
        b = Matrix(other.kernel_inclusion.then(new.inclusion).matrix)
        change = a.gauss_jordan_solve(b)[0]
        self.assertTrue(all(x.q==1 for x in change))
        self.assertEqual(abs(change.det()),1)


if __name__ == "__main__":
    unittest.main()
