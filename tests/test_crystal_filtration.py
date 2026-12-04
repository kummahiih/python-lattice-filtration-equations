"""Independent controls for canonical rank-three crystal filtrations."""
import unittest
from fractions import Fraction as F
from itertools import product
from math import gcd
from sympy import pi, sqrt
from lattice_filtration_equations import (
    canonical_small_filtration, canonical_period_filtration,
    canonical_crystal_filtration, crystal_stage, generator_labels, t, s, d, l, f)
from lattice_filtration_equations.crystal_filtration_examples import cell_periods, examples_filtration
from lattice_filtration_equations.crystal_examples import examples
from lattice_filtration_equations.dual_examples import rational_filtration, determinant, inverse, restricted_gram


class CrystalFiltrationTests(unittest.TestCase):
    def test_existing_solver(self):
        for gram in (((1,),),((2,0),(0,3)),((5,1),(1,1)),((2,1),(1,2)),
                     ((4,0,0),(0,1,0),(0,0,4)),((1,0,0),(0,4,0),(0,0,9))):
            a=canonical_small_filtration(gram)
            b=rational_filtration(gram)
            self.assertEqual([(x.rank,x.det_squared,x.quotient_det_squared) for x in a.stages],
                             [(x.rank,x.det_squared,x.quotient_det_squared) for x in b])

    def test_real_cell_examples_and_reciprocal(self):
        results=examples_filtration()
        self.assertEqual([x.vertices for _,x in results],[(0,3),(0,1,3),(0,2,3)])
        for _,x in results:
            dual=x.reciprocal()
            self.assertEqual(dual.gram,inverse(x.gram))
            self.assertEqual(dual.vertices,tuple(3-r for r in reversed(x.vertices)))
            self.assertEqual(tuple(q.quotient_det_squared for q in dual.stages[1:]),
                             tuple(1/q.quotient_det_squared for q in reversed(x.stages[1:])))
        self.assertEqual(results[1][1].stage_periods(1),((0,0,F(29587,10000)),))
        self.assertTrue(all(v[2]==0 for v in results[2][1].stage_periods(1)))

    def test_hexagonal_transition(self):
        for c,ranks in ((F(9,10),(0,1,3)),(F(19,20),(0,2,3)),(F(1),(0,2,3))):
            report=canonical_period_filtration(cell_periods(1,c,pi/3))
            self.assertEqual(report.vertices,ranks)
            self.assertEqual(report.gram,((1,F(1,2),0),(F(1,2),1,0),(0,0,c*c)))

    def test_nonorthogonal_basis_and_rank_minima(self):
        # Unimodular change of the diagonal (1,4,9) fixture.
        B=((1,1,0),(0,1,1),(0,0,1))
        g=tuple(tuple(sum(a*b*w for a,b,w in zip(x,y,(1,4,9))) for y in B) for x in B)
        result=canonical_small_filtration(g)
        self.assertEqual(result.rank_minima,(1,1,4,36))
        self.assertEqual(result.vertices,(0,1,2,3))
        self.assertEqual(abs(determinant(result.stages[-1].basis)),1)
        for stage in result.stages:
            self.assertEqual(stage.basis,result.stages[-1].basis[:stage.rank])
            self.assertEqual(determinant(restricted_gram(g,stage.basis)),stage.det_squared)
        # FCC and BCC primitive Gram matrices: neither gets a spurious stage.
        for gram,minima in (
                (((2,1,1),(1,2,1),(1,1,2)),(1,2,3,4)),
                (((3,-1,-1),(-1,3,-1),(-1,-1,3)),(1,3,8,16))):
            out=canonical_small_filtration(gram)
            self.assertEqual(out.rank_minima,minima)
            self.assertEqual(out.vertices,(0,3))

    def test_independent_explicit_plane_controls(self):
        # Explicit cross products from a small box independently enumerate
        # primitive planes for these well-conditioned fixtures.
        vectors=tuple(v for v in product(range(-1,2),repeat=3) if gcd(*v)==1)
        for g in (((3,1,0),(1,2,1),(0,1,3)),((2,1,1),(1,3,0),(1,0,3))):
            result=canonical_small_filtration(g)
            line=min(restricted_gram(g,(v,))[0][0] for v in vectors)
            planes=[]
            for u in vectors:
                for v in vectors:
                    cross=(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
                    if gcd(*cross)==1:
                        planes.append(determinant(restricted_gram(g,(u,v))))
            self.assertEqual(result.rank_minima[1:3],(line,min(planes)))

    def test_crystal_motif_not_used_as_basis(self):
        X,_=examples()
        self.assertEqual(canonical_crystal_filtration(X).vertices,(0,3))
        for transformed in (t(X,pi/3),f(X,(1,0,0)),d(X,(1,2,3)),l(X,"other"),s(X,2)):
            self.assertEqual(canonical_crystal_filtration(transformed).vertices,(0,3))
        self.assertEqual(crystal_stage(X,0),X.motif)
        self.assertEqual(crystal_stage(X,1).patch(1),X.patch(1))
        self.assertEqual(canonical_crystal_filtration(s(X,2)).stages[-1].det_squared,64)

    def test_rejections(self):
        for bad in (((1,2),(2,1)),((1,1),(1,1))):
            with self.assertRaises(ValueError):
                canonical_small_filtration(bad)
        with self.assertRaises(ValueError):
            canonical_small_filtration(((1,0),(0,1)),max_candidates=1)
        with self.assertRaises(TypeError):
            canonical_small_filtration(((1.0,),))
        with self.assertRaises(TypeError):
            canonical_small_filtration(((sqrt(2),),))
        with self.assertRaises(NotImplementedError):
            canonical_small_filtration(tuple(tuple(int(i==j) for j in range(4)) for i in range(4)))


if __name__ == "__main__":
    unittest.main()
