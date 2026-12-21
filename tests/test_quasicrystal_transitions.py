"""Regression and independent small-rank controls for chapter LXXXVII."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path

from sympy import Matrix
from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.quasicrystal import quasicrystal
from lattice_filtration_equations.quasicrystal_transitions import (
    paired_parent_filtration, ScaledWindow, density_ratio, RationalParentDeformation,
)
from lattice_filtration_equations import generator_labels
from lattice_filtration_equations.quasicrystal_transition_examples import render_svg, render_deformation_svg


class ParentTransitions(unittest.TestCase):
    def test_exact_walls_and_symmetry(self):
        Q = quasicrystal("octagonal")
        U = Q.rotation_matrix()
        for t,ranks in [(0,(0,4)),(F(1,2),(0,4)),(F(3,5),(0,4)),
                        (F(3,4),(0,2,4)),(-F(3,4),(0,2,4))]:
            result = paired_parent_filtration((t,t))
            self.assertTrue(result.verify())
            self.assertEqual(result.vertices,ranks)
            G = Matrix(result.gram)
            self.assertEqual(U.T*G*U == G,t == 0)
            B = Matrix(result.stages[-1].basis)
            self.assertEqual(abs(B.det()),1)
            for stage in result.stages[1:]:
                A = Matrix(stage.basis)
                self.assertEqual((A*G*A.T).det(),result.rank_minima[stage.rank])
        self.assertEqual(paired_parent_filtration((F(1,2),),unpaired=2).vertices,(0,2,4))
        self.assertEqual(paired_parent_filtration((F(3,4),),unpaired=2).vertices,(0,1,2,4))
        self.assertEqual(paired_parent_filtration((F(3,4),)*4,unpaired=3).vertices,(0,4,8,11))

    def test_small_solver_independent(self):
        for t in (F(0),F(1,2),F(3,5),F(3,4),-F(4,5)):
            for extra in (0,1):
                a = paired_parent_filtration((t,),unpaired=extra)
                b = canonical_small_filtration(a.gram)
                self.assertTrue(a.verify())
                self.assertTrue(b.verify())
                self.assertEqual(a.vertices,b.vertices)
                self.assertEqual(a.rank_minima,b.rank_minima)
                dual = canonical_small_filtration(Matrix(a.gram).inv().tolist())
                n = len(a.gram)
                self.assertEqual(dual.vertices,tuple(n-r for r in reversed(a.vertices)))

    def test_paired_replay_accepts_different_complements(self):
        a = paired_parent_filtration((F(3,4),))
        b = canonical_small_filtration(a.gram)
        self.assertNotEqual(a.stages[-1].basis,b.stages[-1].basis)
        r = paired_parent_filtration((F(3,4),)*2)
        x,y,u,v = r.stages[-1].basis
        shear = tuple(i+2*j for i,j in zip(u,x))
        full = replace(r.stages[-1],basis=(x,y,v,shear))
        self.assertTrue(replace(r,stages=(*r.stages[:-1],full)).verify())
        for ts,extra in (((),5), ((F(3,4),)*4,3), ((-F(4,5),F(1,2),F(3,4)),2),
                         ((1-F(1,10**9),),0)):
            self.assertTrue(paired_parent_filtration(ts,unpaired=extra).verify())

    def test_paired_replay_rejects_inconsistent_evidence(self):
        r = paired_parent_filtration((F(3,4),)*2)
        zero,plane,full = r.stages
        x,y,u,v = full.basis
        for stages in (
                (zero,full),
                (replace(zero,quotient_det_squared=1),plane,full),
                (zero,replace(plane,det_squared=F(1,2)),full),
                (zero,plane,replace(full,quotient_det_squared=1)),
                (zero,replace(plane,quotient_rank=1),full),
                (zero,plane,replace(full,basis=(x,y,u,tuple(2*i for i in v)))),
                # The plane attains the minimum but is no longer a prefix.
                (zero,plane,replace(full,basis=(x,u,y,v))),
                # A unimodular adapted basis whose plane misses the minimum.
                (zero,replace(plane,basis=(x,u)),replace(full,basis=(x,u,y,v)))):
            with self.subTest(stages=stages):
                self.assertFalse(replace(r,stages=stages).verify())
        self.assertFalse(replace(r,rank_minima=(1,1,*r.rank_minima[2:])).verify())
        for i,j in ((0,0),(0,1),(0,2)):
            g = [list(row) for row in r.gram]
            g[i][j] += F(1,10)
            self.assertFalse(replace(r,gram=tuple(map(tuple,g))).verify())
        self.assertFalse(r.verify(max_candidates=0))
        ordinary = canonical_small_filtration(((1,0),(0,4)))
        self.assertFalse(ordinary.verify(max_candidates=1))

    def test_rank_four_plane_control(self):
        # Independent bounded integer-pair enumeration: exact fixture control,
        # not the proof that the box exhausts every primitive plane.
        vectors = [v for v in product((-1,0,1),repeat=4) if any(v)]
        for t in (F(1,2),F(3,4)):
            f = paired_parent_filtration((t,t))
            g = f.gram
            def dot(v,w):
                return sum(v[i]*g[i][j]*w[j] for i in range(4) for j in range(4))
            norms = {v:dot(v,v) for v in vectors}
            values = [norms[v]*norms[w]-dot(v,w)**2 for v,w in combinations(vectors,2)]
            self.assertEqual(min(x for x in values if x>0),f.rank_minima[2])

    def test_domain(self):
        for t in (1,-1):
            with self.assertRaises(ValueError):
                paired_parent_filtration((t,))
        for t in (0.5,"1/2"):
            with self.assertRaises(TypeError):
                paired_parent_filtration((t,))
        with self.assertRaises(ValueError):
            paired_parent_filtration(())
        with self.assertRaises(ValueError):
            paired_parent_filtration((),unpaired=True)


class WindowTransitions(unittest.TestCase):
    def test_nested_and_original(self):
        for kind in ("octagonal","pentagonal"):
            Q = quasicrystal(kind)
            small = ScaledWindow(Q,F(1,2))
            base = ScaledWindow(Q)
            large = ScaledWindow(Q,2)
            a,b,c = (set(w.indices(2)) for w in (small,base,large))
            self.assertEqual(b,set(Q.indices(2)))
            self.assertTrue(a < b < c)
            self.assertTrue(all(Q.rotate_index(v) in b for v in b))
            self.assertEqual(len(generator_labels(small.as_term(2,label="site"))),len(a))
            self.assertEqual(density_ratio(F(1,2),2),F(1,4))
            self.assertEqual(density_ratio(F(2,3),5),F(32,243))

    def test_translated_and_boundary(self):
        Q = quasicrystal("octagonal")
        W = ScaledWindow(Q,1,(F(1,2),0))
        a = set(W.indices(2))
        self.assertNotEqual(a,set(Q.indices(2)))
        self.assertTrue(any(Q.rotate_index(v) not in a for v in a))
        # The doubled octagon has an exact closed axis boundary:
        # internal coordinate (1+sqrt(2),0).
        edge = (1,-1,0,1)
        self.assertTrue(ScaledWindow(Q,2).accepts(edge))
        self.assertFalse(ScaledWindow(Q,F(199,100)).accepts(edge))
        self.assertTrue(W.accepts((1,0,0,0)))
        self.assertTrue(ScaledWindow(Q,F(1,100)).accepts((0,0,0,0)))
        with self.assertRaises(ValueError):
            tuple(W.indices(2,max_candidates=10))
        with self.assertRaises(NotImplementedError):
            ScaledWindow(quasicrystal("pentagonal"),1,(1,0))
        with self.assertRaises(TypeError):
            ScaledWindow(Q,0.5)

    def test_reproducible_illustration(self):
        self.assertEqual(render_svg(),render_svg())
        image = Path(__file__).resolve().parents[1] / "doc/images/quasicrystal-transitions.svg"
        self.assertEqual(render_svg(),image.read_text(encoding="utf-8"))
        self.assertIn("0 → 2 → 4",render_svg())
        actual = image.with_name("quasicrystal-parent-deformation.svg")
        self.assertEqual(render_deformation_svg(),actual.read_text(encoding="utf-8"))


class ActualProjectionDeformations(unittest.TestCase):
    def test_identity_and_rational_lift(self):
        for kind in ("octagonal","pentagonal"):
            Q = quasicrystal(kind)
            I = RationalParentDeformation(Q,Matrix.eye(4).tolist())
            for n in product((-1,0,1),repeat=4):
                raw = n if kind == "octagonal" else (*n,-sum(n))
                self.assertEqual(I.accepts(n),Q.accepts(raw))
            n = (1,0,0,0)
            raw = n if kind == "octagonal" else (*n,-sum(n))
            self.assertEqual(I.projection(n),Q.projection(raw))
            self.assertEqual(I.projection(n,internal=True),Q.projection(raw,internal=True))
            self.assertEqual(I.parent_gram(),Q.parent_gram())
            self.assertEqual(I.relative_density(),1)

    def test_actual_metric_wall(self):
        Q = quasicrystal("octagonal")
        for t,b,ranks in [(F(5,13),F(12,13),(0,4)),
                          (F(3,5),F(4,5),(0,4)),
                          (F(4,5),F(3,5),(0,2,4))]:
            block = Matrix([[1,t],[0,b]])
            D = RationalParentDeformation(Q,Matrix.diag(block,block).tolist())
            f = paired_parent_filtration((t,t))
            self.assertEqual(D.parent_gram(),Matrix(f.gram))
            self.assertEqual(f.vertices,ranks)
            self.assertEqual(D.relative_density(),1/b**2)

    def test_same_density_different_pattern_and_flag(self):
        from lattice_filtration_equations.dual_examples import rational_filtration
        Q = quasicrystal("octagonal")
        D = RationalParentDeformation(Q,Matrix.diag(F(1,2),F(1,2),2,2).tolist())
        self.assertEqual(D.relative_density(),1)
        self.assertEqual(D.parent_gram().det(),1)
        g = tuple(tuple(F(int(x.p),int(x.q)) for x in row) for row in D.parent_gram().tolist())
        self.assertEqual(tuple(s.rank for s in rational_filtration(g)),(0,2,4))
        n = (1,0,0,0)
        self.assertTrue(D.accepts(n))
        self.assertEqual(D.projection(n),(F(1,2),0))
        self.assertNotIn(D.projection(n),tuple(Q.points(2)))
        self.assertEqual(len(generator_labels(D.as_term(1,label="site"))),len(tuple(D.indices(1))))
        W = ScaledWindow(Q,F(1,2),(F(1,4),0))
        S = RationalParentDeformation(Q,D.matrix,W)
        self.assertEqual(S.relative_density(),F(1,4))
        self.assertEqual(S.parent_gram(),D.parent_gram())
        self.assertEqual(S.accepts(n),True)
        with self.assertRaises(ValueError):
            tuple(D.indices(2,max_candidates=10))

    def test_deformation_domain(self):
        Q = quasicrystal("octagonal")
        with self.assertRaises(ValueError):
            RationalParentDeformation(Q,Matrix.zeros(4).tolist())
        with self.assertRaises(ValueError):
            RationalParentDeformation(Q,((1,),))
        bad = Matrix.eye(4).tolist()
        bad[0][0] = 0.5
        with self.assertRaises(TypeError):
            RationalParentDeformation(Q,bad)
        with self.assertRaises(ValueError):
            RationalParentDeformation(Q,Matrix.eye(4).tolist(),ScaledWindow(quasicrystal("pentagonal")))


if __name__ == "__main__":
    unittest.main()
