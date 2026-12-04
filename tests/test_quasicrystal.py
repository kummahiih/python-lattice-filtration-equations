"""Exact cut-and-project controls, symmetry and finite picture."""
import unittest
from pathlib import Path
from sympy import Matrix, Rational, sqrt, simplify, symbols, cos, sin, pi
from lattice_filtration_equations import quasicrystal, generator_labels, canonical_filtration
from lattice_filtration_equations.quasicrystal_examples import render_svg


class QuasicrystalTests(unittest.TestCase):
    def test_projection_and_window(self):
        O=quasicrystal()
        self.assertEqual(O.projection((0,1,0,0)),(sqrt(2)/2,sqrt(2)/2))
        self.assertEqual(O.projection((0,1,0,0),internal=True),(-sqrt(2)/2,sqrt(2)/2))
        self.assertFalse(O.accepts((2,0,0,0)))
        self.assertTrue(O.accepts((1,0,0,0)))
        P=quasicrystal("pentagonal")
        n=(1,-1,0,0,0)
        for internal in (False,True):
            k=2 if internal else 1
            q=P.projection(n,internal=internal)
            self.assertEqual(simplify(q[0]-(1-cos(k*2*pi/5))),0)
            self.assertEqual(simplify(q[1]+sin(k*2*pi/5)),0)
        self.assertFalse(P.accepts(n))
        self.assertTrue(P.accepts((0,0,0,0,0)))

    def test_rotation_and_injectivity_in_sample(self):
        for kind,count in (("octagonal",481),("pentagonal",131)):
            Q=quasicrystal(kind)
            rows=set(Q.indices(5))
            self.assertEqual(len(rows),count)
            self.assertEqual({Q.rotate_index(n) for n in rows},rows)
            small=tuple(Q.indices(1))
            self.assertEqual(len(set(Q.points(1))),len(small))
            self.assertEqual(len(generator_labels(Q.as_term(1,label="site"))),len(small))

    def test_parent_filtration(self):
        O=quasicrystal()
        P=quasicrystal("pentagonal")
        self.assertEqual(O.parent_gram(),Matrix.eye(4))
        self.assertEqual(P.parent_gram(),Matrix(4,4,lambda i,j:1+int(i==j)))
        self.assertEqual(tuple(s.rank for s in canonical_filtration(tuple(tuple(int(i==j) for j in range(4)) for i in range(4)))),(0,4))
        a,b=symbols("a b",positive=True)
        for Q in (O,P):
            self.assertEqual(Q.canonical_parent_ranks(),(0,4))
            self.assertEqual(Q.canonical_parent_ranks(1,16),(0,4))
            self.assertEqual(Q.canonical_parent_ranks(a,b),(0,4))
            self.assertEqual(simplify(Q.parent_gram(1,16).det()-Q.parent_gram().det()*16**2),0)
            with self.assertRaises(ValueError):
                Q.parent_gram(1,0)

    def test_validation(self):
        Q=quasicrystal("pentagonal")
        for n in ((1,0,0,0,0),(0,0,0,0),(0.0,0,0,0,0)):
            with self.assertRaises(ValueError):
                Q.projection(n)
        with self.assertRaises(ValueError):
            tuple(Q.indices(5,max_candidates=10))

    def test_figure(self):
        root=Path(__file__).resolve().parents[1]
        self.assertEqual(render_svg(),(root/"doc/images/quasicrystals.svg").read_text(encoding="utf-8"))


if __name__=="__main__":
    unittest.main()
