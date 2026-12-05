from dataclasses import replace
from fractions import Fraction as F
import random
import unittest

from sympy import Matrix

from lattice_filtration_equations.orthogonal import (
    OrthogonalSum, coordinate_blocks, orthogonal_components,
    orthogonal_split, orthogonal_sum,
)
from lattice_filtration_equations.transformations import Lattice


class OrthogonalTests(unittest.TestCase):
    def test_interleaved_components(self):
        a = Lattice("L", ((2, 0, 1), (0, 3, 0), (1, 0, 2)))
        self.assertEqual(coordinate_blocks(a), ((0, 2), (1,)))
        s = orthogonal_components(a)
        self.assertTrue(s.verify())
        self.assertEqual(tuple(c.rank for c in s.components), (2, 1))
        self.assertEqual(tuple(c.det_squared for c in s.components), (3, 3))
        d, term = s.as_equation()
        self.assertTrue(d.check_term(term))
        self.assertEqual({(e.source, e.sink) for e in term.operations},
                         {("L-part-1", "L"), ("L-part-2", "L")})
        self.assertFalse(replace(s, retractions=s.retractions[::-1]).verify())

    def test_oblique_integral_split_and_negative_controls(self):
        a = Lattice("A", ((1, 1), (1, 2)))
        self.assertEqual(coordinate_blocks(a), ((0, 1),))
        s = orthogonal_split(a, (((1, 0),), ((-1, 1),)))
        self.assertTrue(s.verify())
        self.assertEqual(tuple(c.gram for c in s.components), (((1,),), ((1,),)))
        self.assertEqual(s.projectors[0].matrix, ((1, 1), (0, 0)))
        self.assertEqual(s.projectors[1].matrix, ((0, -1), (0, 1)))
        with self.assertRaisesRegex(ValueError, "not mutually orthogonal"):
            orthogonal_split(a, (((1, 0),), ((0, 1),)))
        square = Lattice("S", ((1, 0), (0, 1)))
        with self.assertRaisesRegex(ValueError, "unimodular"):
            orthogonal_split(square, (((1, 1),), ((1, -1),)))
        with self.assertRaises(ValueError):
            orthogonal_split(square, (((1, 0),), ((F(1, 2), 1),)))
        with self.assertRaises(ValueError):
            orthogonal_split(square, ((), ((1, 0), (0, 1))))
        with self.assertRaises(ValueError):
            orthogonal_split(square, (((1.0, 0),), ((0, 1),)))

    def test_factored_dense_dual_and_norm(self):
        a = Lattice("A", ((2, F(1, 2)), (F(1, 2), 1)))
        b = Lattice("B", ((3,),))
        s = OrthogonalSum(((a, 2), (b, 1)))
        dense = s.materialize()
        independent = Matrix.diag(Matrix(a.gram), Matrix(a.gram), Matrix(b.gram))
        self.assertEqual(Matrix(dense.gram), independent)
        self.assertEqual(s.det_squared(), dense.det_squared)
        self.assertEqual(Matrix(s.dual().materialize().gram), independent.inv())
        self.assertEqual(s.dual().det_squared(), 1 / s.det_squared())
        self.assertEqual(orthogonal_sum(a, b).rank, 3)
        rng = random.Random(90)
        for _ in range(25):
            x = [rng.randint(-3, 3) for _ in range(s.rank)]
            self.assertEqual(s.sparse_norm_squared(dict(enumerate(x))),
                             F((Matrix(x).T * independent * Matrix(x))[0]))

    def test_billion_copies_and_budgets(self):
        a = Lattice("H", ((2, 1), (1, 2)))
        s = OrthogonalSum(((a, 10**9),))
        self.assertEqual(s.rank, 2 * 10**9)
        self.assertEqual(s.determinant_factors, ((3, 10**9),))
        self.assertEqual(s.gram_entry(s.rank-2, s.rank-1), 1)
        self.assertEqual(s.gram_entry(1, 2), 0)
        self.assertEqual(s.sparse_norm_squared({0: 1, 1: -1, s.rank-1: 2}), 10)
        self.assertEqual(s.dual().determinant_factors, ((F(1, 3), 10**9),))
        with self.assertRaisesRegex(ValueError, "bit budget"):
            s.det_squared()
        with self.assertRaisesRegex(ValueError, "entry budget"):
            s.materialize()
        for bad in (-1, s.rank, True):
            with self.assertRaises(IndexError):
                s.gram_entry(bad, 0)
        with self.assertRaises(ValueError):
            s.sparse_norm_squared({0: F(1, 2)})
        for bad in (0, -1, True, 1.0):
            with self.assertRaises(ValueError):
                OrthogonalSum(((a, bad),))

    def test_random_oblique_splits(self):
        rng = random.Random(91)
        for _ in range(12):
            u = Matrix.eye(3)
            for _ in range(5):
                i, j = rng.sample(range(3), 2)
                u[i, :] = u[i, :] + rng.randint(-2, 2) * u[j, :]
            g = u.T * Matrix.diag(1, 2, 3) * u
            a = Lattice("A", tuple(tuple(int(g[i, j]) for j in range(3)) for i in range(3)))
            v = u.inv().T
            rows = tuple(tuple(int(v[i, j]) for j in range(3)) for i in range(3))
            s = orthogonal_split(a, tuple((row,) for row in rows))
            self.assertTrue(s.verify())
            self.assertEqual(tuple(c.det_squared for c in s.components), (1, 2, 3))
            for j, p in enumerate(s.projectors):
                e = Matrix.diag(*(int(i == j) for i in range(3)))
                self.assertEqual(Matrix(p.matrix), u.inv() * e * u)


if __name__ == "__main__":
    unittest.main()
