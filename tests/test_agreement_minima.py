from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.agreement_filtration import (
    agreement_filtration, compare_inherited, reversal_example,
)
from lattice_filtration_equations.agreement_minima import (
    agreement_minima, saturated_span, tilted_example,
)
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, matmul, transpose, TransformationDiagram,
)


class AgreementMinimaTests(unittest.TestCase):
    def test_saturated_span_not_generator_span(self):
        k = saturated_span(((2,0,0),(0,3,0)),3)
        self.assertTrue(k.verify())
        self.assertEqual(k.rank,2)
        for x in product(range(-2,3),repeat=3):
            if x[2] == 0:
                z = k.coordinates(x)
                self.assertEqual(tuple(sum(a*b for a,b in zip(row,z))
                                       for row in k.columns),x)
            else:
                with self.assertRaises(ValueError):
                    k.coordinates(x)
        self.assertEqual(saturated_span((),3).rank,0)
        self.assertEqual(saturated_span(((1,0),(0,2)),2).rank,2)

    def test_tilted_degree_and_minima_differ(self):
        f = tilted_example()
        m = agreement_minima(f)
        self.assertTrue(m.verify())
        self.assertEqual(f.ranks,(0,2))
        self.assertEqual(m.minima.squared_minima,(6,7))
        self.assertEqual(m.ranks,(0,1,2))
        self.assertEqual(tuple(s.canonical_index for s in m.stages),(None,1))
        c = compare_inherited(f)
        self.assertEqual(tuple(s.rank for s in c.stages),(0,1,2))
        self.assertEqual(tuple(s.intrinsic_index for s in c.stages),(0,None,1))
        self.assertEqual(Matrix(m.stages[0].ambient_entry.matrix).row_join(
                         Matrix([1,-1,0])).rank(),1)
        self.assertEqual(m.stages[0].inclusion.source.det_squared,6)
        self.assertIsNone(m.stage_at(F(11,2)))
        self.assertEqual(m.stage_at(6),m.stages[0])
        self.assertEqual(m.stage_at(F(13,2)),m.stages[0])
        self.assertEqual(m.stage_at(7),m.stages[1])
        for bad in (-1,6.0,True):
            with self.assertRaises(ValueError):
                m.stage_at(bad)
        self.assertFalse(m.verify(max_candidates=1))
        with self.assertRaises(ValueError):
            agreement_minima(f,max_candidates=1)

    def test_direct_short_point_spans(self):
        for f in (tilted_example(),agreement_filtration(reversal_example()),
                  agreement_filtration(reversal_example((1,1,2),(1,1,0)))):
            m = agreement_minima(f)
            g = Matrix(f.domain.inclusion.source.gram)
            for s in m.stages:
                # The examples have all eligible vectors in [-3,3]^2.
                # Independently confirm the certified enumeration box fits.
                self.assertTrue(all(-3<=a<=b<=3 for a,b in m.minima.box))
                cols = [Matrix(x) for x in product(range(-3,4),repeat=2)
                        if (Matrix(x).T*g*Matrix(x))[0]<=s.squared_radius]
                short = Matrix.hstack(*cols)
                basis = Matrix(s.kernel.columns)
                self.assertEqual(short.rank(),s.rank)
                self.assertEqual(short.row_join(basis).rank(),s.rank)
                for x in cols:
                    s.kernel.coordinates(tuple(int(a) for a in x))
            self.assertTrue(m.verify())

    def test_reversal_and_tied_threshold(self):
        m = agreement_minima(agreement_filtration(reversal_example()))
        self.assertEqual(m.minima.squared_minima,(9,13))
        self.assertEqual(tuple(s.canonical_index for s in m.stages),(1,2))
        self.assertEqual(Matrix(m.stages[0].ambient_entry.matrix).row_join(
                         Matrix([0,0,1])).rank(),1)
        t = agreement_minima(agreement_filtration(reversal_example((1,1,2),(1,1,0))))
        self.assertEqual(t.minima.squared_minima,(2,2))
        self.assertEqual(t.ranks,(0,2))
        self.assertEqual(t.stages[0].canonical_index,1)
        self.assertIsNone(t.stage_at(1))

    def test_rechart_and_restricted_rewrite(self):
        f = tilted_example()
        d = f.domain
        u = ((1,1),(0,1))
        cols = matmul(d.kernel.columns,u)
        b = tuple(tuple(int(x) for x in row)+old[d.rank:]
                  for row,old in zip(cols,d.kernel.basis))
        k = replace(d.kernel,basis=b)
        g = matmul(transpose(cols),matmul(d.inclusion.target.gram,cols))
        new = replace(d,kernel=k,inclusion=LatticeMap(Lattice("Knew",g),
                                                      d.inclusion.target,cols))
        self.assertTrue(new.verify())
        m = agreement_minima(agreement_filtration(new))
        original = agreement_minima(f)
        self.assertTrue(m.verify())
        self.assertEqual(m.minima.squared_minima,original.minima.squared_minima)
        for s,t in zip(m.stages,original.stages):
            self.assertEqual(Matrix(s.ambient_entry.matrix).row_join(
                             Matrix(t.ambient_entry.matrix)).rank(),s.rank)
            self.assertTrue(prove_equal(*new.composition.restricted_expressions(s.ambient_entry)))
            diagram = TransformationDiagram((s.ambient_entry,new.composition.replacement,
                                               s.restricted))
            C,I = diagram.C,diagram.I
            a,b,t = s.ambient_entry.source.name,s.ambient_entry.target.name,s.restricted.target.name
            self.assertTrue(diagram.verify_rewrite(C(a)*C(b)*C(t)+C(a)*C(t),
                                                   C(a)*(C(b)+I)*C(t)))
        self.assertFalse(replace(m,stages=m.stages[::-1]).verify())
        self.assertFalse(replace(m,stages=(replace(m.stages[0],squared_radius=6.0),
                                          m.stages[1])).verify())
        self.assertFalse(replace(m,stages=(replace(m.stages[0],canonical_index=1),
                                          m.stages[1])).verify())
        self.assertFalse(replace(m,minima=replace(m.minima,vectors=m.minima.vectors[::-1])).verify())

    def test_zero_rank_excluded(self):
        with self.assertRaises(ValueError):
            agreement_minima(agreement_filtration(reversal_example((1,),(1,))))


if __name__ == "__main__":
    unittest.main()
