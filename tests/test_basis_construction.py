"""Independent exact controls for the LXXXIX basis certificate."""
from dataclasses import replace
from fractions import Fraction as F
import random
import unittest

from sympy import Matrix

from lattice_filtration_equations.basis_construction import (
    basis_from_full_rank, gram_schmidt_squared,
)
from lattice_filtration_equations.transformations import Lattice


class BasisConstructionTests(unittest.TestCase):
    def test_nonprimitive_prefix(self):
        l = Lattice("square", ((1, 0), (0, 1)))
        c = basis_from_full_rank(l, ((2, 0), (3, 2)))
        self.assertEqual(c.basis, ((1, 0), (0, 1)))
        self.assertEqual(c.input_squared, (4, 4))
        self.assertEqual(c.basis_squared, (1, 1))
        self.assertEqual(c.index, 4)
        self.assertTrue(c.basis_change.is_isometric_isomorphism)
        self.assertFalse(replace(c, triangular=((1, 0), (3, 2))).verify())
        self.assertFalse(replace(c, basis_squared=(4, 4)).verify())

    def test_size_reduction(self):
        l = Lattice("skew", ((1, F(3, 2)), (F(3, 2), 4)))
        c = basis_from_full_rank(l, ((1, 0), (3, 1)))
        self.assertEqual(c.basis, ((1, 0), (-2, 1)))
        self.assertEqual(c.input_squared, (1, F(7, 4)))
        self.assertEqual(c.basis_squared, c.input_squared)
        self.assertEqual(c.index, 1)
        self.assertTrue(c.verify())

    def test_random_exact_prefixes(self):
        rng = random.Random(89)
        for n in range(1, 6):
            for _ in range(8):
                x = Matrix(n, n, lambda i, j: rng.randint(-3, 3))
                g = x.T * x + Matrix.eye(n)
                l = Lattice("L", tuple(tuple(F(int(g[i, j]), 3)
                                             for j in range(n)) for i in range(n)))
                while True:
                    v = Matrix(n, n, lambda i, j: rng.randint(-4, 4))
                    if v.det():
                        break
                rows = tuple(tuple(int(v[i, j]) for j in range(n)) for i in range(n))
                c = basis_from_full_rank(l, rows)
                self.assertTrue(c.verify())
                b = Matrix(c.basis)
                self.assertEqual(abs(b.det()), 1)
                self.assertEqual(c.index, abs(v.det()))
                for k in range(1, n + 1):
                    self.assertEqual(v[:k, :].col_join(b[:k, :]).rank(), k)
                for basis, lengths in ((v, c.input_squared), (b, c.basis_squared)):
                    gram = basis * g * basis.T / 3
                    previous = 1
                    for k, length in enumerate(lengths, 1):
                        d = gram[:k, :k].det()
                        self.assertEqual(length, F(d / previous))
                        previous = d

    def test_invalid_inputs(self):
        l = Lattice("L", ((1, 0), (0, 1)))
        for v in (((1, 0), (2, 0)), ((1, 0),), ((1.0, 0), (0, 1)),
                  ((F(1, 2), 0), (0, 1)), ((True, 0), (0, 1))):
            with self.assertRaises(ValueError):
                basis_from_full_rank(l, v)
        for g in ((), ((1, 2), (2, 1)), ((1, 0), (1, 1)), ((1.0,),)):
            with self.assertRaises(ValueError):
                gram_schmidt_squared(g)


if __name__ == "__main__":
    unittest.main()
