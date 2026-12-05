import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from category_equations import from_operator
from lattice_filtration_equations.transformations import Lattice,LatticeMap,identity_matrix,change_basis
from lattice_filtration_equations.lazy_lattice import lazy_lattice
from lattice_filtration_equations.euclidean_minima import successive_minima,distance_squared
from lattice_filtration_equations.length_synthesis import synthesize_lengths
from lattice_filtration_equations.length_refinement import (
    quadratic_content,refine_lengths,synthesize_refined_lengths,refine_incidence_lengths,
    RefinementCertificate,_ceil_grid,
)
from lattice_filtration_equations.filtration_length_bounds import LengthLower


class RefinementTests(unittest.TestCase):
    def assert_reference(self,L,result):
        state = result.check()
        actual = successive_minima(L).squared_minima
        self.assertEqual(state.lattice,L)
        self.assertTrue(result.verify())
        for s,interval in zip(actual,state.intervals):
            self.assertLessEqual(interval.lower,s)
            self.assertLessEqual(s,interval.upper)
            self.assertEqual((s/state.norm_grid).denominator,1)
        for w in state.windows:
            self.assertGreaterEqual(prod(actual[w.a:w.j])**w.exponent,w.lower)

    def test_hexagonal_grid_closes_gap(self):
        H = Lattice("H",((2,1),(1,2)))
        base = synthesize_lengths(H)
        self.assertFalse(base.check().exact)
        c = refine_lengths((base.certificate,))
        state = c.check()
        self.assertEqual(state.norm_grid,2)
        self.assertEqual(state.volume_grids,(2,3))
        self.assertEqual(state.squared_minima,(2,2))
        self.assert_reference(H,c)
        wrong = LatticeMap(H,H,((2,0),(0,1)))
        with self.assertRaises(ValueError): synthesize_refined_lengths(H,charts=(wrong,))

    def test_content_and_volume_grid(self):
        L = Lattice("rational",((F(2,3),F(1,3)),(F(1,3),F(2,3))))
        self.assertEqual(quadratic_content(L),F(2,3))
        for x in product(range(-3,4),repeat=2):
            self.assertEqual((distance_squared(L,x,(0,0))/quadratic_content(L)).denominator,1)
        a = change_basis(L,((1,2),(0,1)),"changed")
        self.assertEqual(quadratic_content(a.source),quadratic_content(L))
        D = Lattice("D",((2,0,0),(0,4,0),(0,0,8)))
        base = synthesize_lengths(D).certificate
        c = refine_lengths((base,))
        self.assertEqual(c.check().volume_grids,(2,8,64))
        self.assertEqual(c.check().squared_minima,(2,4,8))
        limited = refine_lengths((base,),max_compound_rank=1)
        self.assertEqual(limited.check().volume_grids,(2,None,64))
        self.assertEqual(limited.check().squared_minima,(2,4,8))
        self.assert_reference(D,c)

    def test_exact_grid_search(self):
        b = LengthLower(2,0,"test",2,F(3))
        self.assertEqual(_ceil_grid(b,F(1,2),F(9,4),1000),2)
        self.assertEqual(_ceil_grid(LengthLower(1,0,"test",2,F(4)),F(2),F(3),1000),2)
        with self.assertRaises(ArithmeticError): _ceil_grid(b,F(2),F(3,2),1000)

    def test_portfolio_and_isolation(self):
        L = Lattice("L",((4,2),(2,5)))
        a = change_basis(L,((1,2),(0,1)),"A")
        baseline = synthesize_lengths(L).certificate
        one = refine_lengths((baseline,)).check()
        c = synthesize_refined_lengths(L,charts=(a,))
        state = c.check()
        self.assertEqual(state.proof_count,2)
        self.assert_reference(L,c)
        for x,y in zip(one.intervals,state.intervals):
            self.assertGreaterEqual(y.lower,x.lower)
            self.assertLessEqual(y.upper,x.upper)
        # Determinant 16 and second upper 5 imply first >=16/5.
        self.assertEqual(state.intervals[0].lower,4)

    def test_incidence_and_bad_proofs(self):
        _,_,C = from_operator(lambda a,b:None)
        term = C("a","b")*C("X")
        metric = lazy_lattice(term)
        c = refine_incidence_lengths(metric)
        self.assertEqual(c.check().squared_minima,(2,2))
        self.assertTrue(c.verify(metric))
        self.assertFalse(c.verify(lazy_lattice(term,cardinalities={"X":2})))
        self.assertFalse(replace(c,rows=tuple(reversed(c.rows))).verify(metric))
        H = Lattice("H",((2,1),(1,2)))
        base = synthesize_lengths(H).certificate
        other = synthesize_lengths(Lattice("different",H.gram)).certificate
        with self.assertRaises(ValueError): refine_lengths((base,other))
        with self.assertRaises(ValueError): refine_lengths((base.check(),))
        with self.assertRaises(ValueError): refine_lengths((base,)*6)
        with self.assertRaises(ValueError): refine_lengths((base,),max_compound_rank=0)
        self.assertFalse(RefinementCertificate((base,)).verify(max_bits=1))
        self.assertFalse(RefinementCertificate((base,)).verify(max_entries=1))


if __name__=="__main__":
    unittest.main()
