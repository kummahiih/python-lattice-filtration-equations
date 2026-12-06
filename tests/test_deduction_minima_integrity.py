"""Integrity regressions for finite deduction and Euclidean evidence."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from types import SimpleNamespace
from category_equations import from_operator
from lattice_filtration_equations.graph_completion import complete_relations, relation_pullback
from lattice_filtration_equations.compositional_deduction import deduce
from lattice_filtration_equations.kernel_deduction import discover_kernel
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.euclidean_minima import successive_minima, closest_point
from lattice_filtration_equations.svp_benchmark import enumerate_shortest, gauss_shortest
from lattice_filtration_equations.symbolic_shortest_vector import symbolic_shortest_vector
from lattice_filtration_equations.lightweight_svp import lightweight_shortest_vector
from lattice_filtration_equations.basis_construction import basis_from_full_rank
from lattice_filtration_equations.length_synthesis import LengthSynthesis, synthesize_lengths


class DeductionMinimaIntegrityTests(unittest.TestCase):
    def test_satisfying_graph_is_not_necessarily_unique(self):
        _,_,C = from_operator(lambda a,b: None)
        term = C("a")*C("v")
        rows,cols,unknown = ("a","x","y"),("v",),("x","y")
        unique = complete_relations(term,rows,cols,unknown,((1,-1,0),(0,0,1)))
        self.assertTrue(unique.verify())
        self.assertTrue(relation_pullback(unique).is_isometric_embedding)
        ambiguous = complete_relations(term,rows,cols,unknown,((1,-1,-1),))
        self.assertEqual(ambiguous.count,2)
        forged = replace(unique,relations=ambiguous.relations,residuals=ambiguous.residuals)
        self.assertFalse(forged.verify())
        with self.assertRaises(ValueError):
            relation_pullback(forged)
        self.assertFalse(replace(unique,column_counts=(2,)).verify())
        self.assertFalse(replace(unique,count=True).verify())
        self.assertFalse(replace(unique,residuals=()).verify())
        self.assertFalse(replace(unique,unknown=("y",)).verify())
        self.assertFalse(unique.verify(max_patterns=2))

    def test_deduction_rejects_malformed_premise_ledger(self):
        _,_,C = from_operator(lambda a,b: None)
        term = C("a")*C("v")
        d = deduce(term,("a","x"),("v",),("x",),((1,-1),))
        self.assertTrue(d.verify())
        self.assertFalse(replace(d,premises=(replace(d.premises[0],coefficients=(1.0,-1)),)).verify())
        self.assertFalse(replace(d,max_local_unknown=True).verify())
        self.assertFalse(replace(d,steps=iter(d.steps)).verify())
        self.assertFalse(replace(d,steps=(replace(d.steps[0],completion=SimpleNamespace(
            original=term,predicted=d.steps[0].inferred,verify=lambda:True)),)).verify())

    def test_kernel_budget_and_complete_candidate_replay(self):
        g = ((1,0,0),(0,1,0),(0,0,1))
        z = discover_kernel(g,max_combinations=0)
        self.assertTrue(z.verify())
        self.assertFalse(z.exhausted)
        self.assertFalse(replace(z,exhausted=True).verify())
        self.assertFalse(replace(z,examined=True).verify())
        full = discover_kernel(g,radius=1,max_combinations=100)
        self.assertTrue(full.verify())
        self.assertTrue(full.exhausted)
        self.assertFalse(replace(full,examined=0).verify())
        self.assertFalse(replace(full,radius=0).verify())
        self.assertFalse(replace(full,candidates=full.raw,sparse=full.raw).verify())
        bad=replace(full.raw[0],norm=float(full.raw[0].norm))
        self.assertFalse(bad.verify(full.basis,g,1))
        self.assertFalse(replace(full,raw=(bad,*full.raw[1:])).verify())

    def test_exact_enumeration_and_gauss_records(self):
        L = Lattice("square",((1,0),(0,1)))
        m = successive_minima(L)
        self.assertEqual(m.squared_minima,(1,1))
        self.assertTrue(m.verify())
        self.assertFalse(replace(m,squared_minima=(True,1)).verify())
        self.assertFalse(replace(m,vectors=tuple(tuple(float(x) for x in v) for v in m.vectors)).verify())
        c = closest_point(L,(F(1,2),F(1,2)))
        self.assertEqual(c.multiplicity,4)
        self.assertTrue(c.verify())
        self.assertFalse(replace(c,multiplicity=4.0).verify())
        self.assertFalse(replace(c,point=tuple(float(x) for x in c.point)).verify())
        for s in (enumerate_shortest(L),gauss_shortest(L)):
            self.assertTrue(s.verify())
            self.assertEqual(s.squared_length,1)
            self.assertFalse(replace(s,squared_length=1.0).verify())

    def test_symbolic_search_selected_vector_must_be_integral(self):
        _,_,C = from_operator(lambda a,b: None)
        L = Lattice("square",((1,0),(0,1)))
        term = C("+a")*C("a")+C("+b")*C("b")
        for solve in (symbolic_shortest_vector,lightweight_shortest_vector):
            s = solve(L,("a","b"),term)
            self.assertTrue(s.verify())
            self.assertFalse(replace(s,vector=tuple(float(x) for x in s.vector)).verify())
            self.assertFalse(replace(s,candidates=tuple(list(x) for x in s.candidates)).verify())

    def test_basis_and_length_proof_cannot_be_substituted(self):
        L = Lattice("square",((1,0),(0,1)))
        b = basis_from_full_rank(L,((2,0),(1,3)))
        self.assertTrue(b.verify())
        self.assertFalse(replace(b,basis_squared=tuple(float(x) for x in b.basis_squared)).verify())
        self.assertFalse(replace(b,vectors=iter(b.vectors)).verify())
        s = synthesize_lengths(L)
        self.assertTrue(s.verify())
        fake = LengthSynthesis(SimpleNamespace(verify=lambda **kw:True,
                    check=lambda **kw:s.check()),())
        self.assertFalse(fake.verify())
        with self.assertRaises(TypeError):
            fake.check()


if __name__ == "__main__":
    unittest.main()
