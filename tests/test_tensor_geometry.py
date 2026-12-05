from fractions import Fraction as F
from itertools import product
import random
import unittest

from sympy import Matrix, kronecker_product, sqrt, expand

from lattice_filtration_equations.tensor_geometry import (
    BarnesWall, TensorProduct, barnes_wall_lattice, tensor_product, tensor_power,
)
from lattice_filtration_equations.transformations import Lattice


class TensorGeometryTests(unittest.TestCase):
    def test_general_tensor(self):
        a = Lattice("A", ((2, F(1, 2)), (F(1, 2), 1)))
        b = Lattice("B", ((3, 0, 0), (0, 2, 1), (0, 1, 2)))
        t = tensor_product(a, b)
        g = kronecker_product(Matrix(a.gram), Matrix(b.gram))
        self.assertEqual(Matrix(t.materialize().gram), g)
        self.assertEqual(t.det_squared(), g.det())
        self.assertEqual(Matrix(t.dual().materialize().gram), g.inv())
        x = Matrix([1, 2, 0, -3, 0, 1])
        self.assertEqual(t.sparse_norm_squared(dict(enumerate(map(int, x)))),
                         F((x.T * g * x)[0]))
        self.assertEqual(tensor_power(a, 0).materialize().gram, ((1,),))
        self.assertEqual(tensor_power(a, 2).materialize().gram,
                         tensor_product(a, a).materialize().gram)

    def test_large_tensor_and_budgets(self):
        h = Lattice("H", ((2, 1), (1, 2)))
        t = tensor_power(h, 30)
        self.assertEqual(t.rank, 2**30)
        self.assertEqual(t.determinant_factors, ((3, 30 * 2**29),))
        self.assertEqual(t.gram_entry(0, t.rank-1), 1)
        self.assertEqual(t.sparse_norm_squared({0: 1, t.rank-1: -1}), 2**31-2)
        with self.assertRaises(ValueError):
            t.det_squared()
        with self.assertRaises(ValueError):
            t.materialize()
        with self.assertRaises(ValueError):
            t.sparse_norm_squared({0: 1, 1: 1}, max_pairs=3)
        for level in (-1, True, 4097):
            with self.assertRaises(ValueError):
                tensor_power(h, level)
        with self.assertRaises(ValueError):
            TensorProduct(())

    def test_ring_slice_independent_reference(self):
        root = sqrt(2)
        a = Matrix([[root, 1], [0, 1]])
        rng = random.Random(91)
        for level in range(4):
            raw = Matrix([[1]])
            for _ in range(level):
                raw = kronecker_product(raw, a)
            inv = raw.inv()
            n = 2**level
            for prime in (False, True):
                bw = BarnesWall(level, prime)
                b = Matrix(bw.basis())
                self.assertEqual(abs(b.det())**2, bw.det_squared())
                self.assertEqual(Matrix(bw.materialize().gram), b * b.T)
                ginv = (b * b.T).inv()
                self.assertEqual(Matrix(n, n, lambda i, j: bw.dual_gram_entry(int(i), int(j))), ginv)

                def in_ring_slice(x):
                    y = inv * Matrix(x) * (root if prime else 1)
                    for z in y:
                        z = expand(z)
                        if not (z.coeff(root).is_Integer and
                                expand(z - z.coeff(root)*root).is_Integer):
                            return False
                    return True

                for row in bw.basis():
                    self.assertTrue(in_ring_slice(row))
                for _ in range(12):
                    coeff = tuple(rng.randint(-3, 3) for _ in range(n))
                    physical = bw.encode(coeff)
                    self.assertEqual(tuple(Matrix(1, n, coeff) * b), physical)
                    self.assertEqual(bw.decode(physical), coeff)
                    self.assertTrue(in_ring_slice(physical))
                    arbitrary = tuple(rng.randint(-4, 4) for _ in range(n))
                    self.assertEqual(bw.contains(arbitrary), in_ring_slice(arbitrary))

    def test_d4_and_binary_discriminant(self):
        d4 = barnes_wall_lattice(2, prime=True)
        for x in product(range(-1, 2), repeat=4):
            self.assertEqual(d4.contains(x), sum(x) % 2 == 0)
        self.assertEqual(d4.det_squared(), 4)
        self.assertEqual(BarnesWall(2).det_squared(), 64)
        for level in (2, 4):
            bw = BarnesWall(level, True)
            g = Matrix(bw.binary_lattice().gram)
            inv = g.inv()
            self.assertEqual(g.det(), 2 ** (bw.rank // 2))
            self.assertTrue(all(x.is_Integer for x in g))
            self.assertTrue(all(x.is_Integer for x in 2*inv))
            self.assertEqual(Matrix(bw.rank, bw.rank, lambda i, j: bw.binary_dual_gram_entry(int(i), int(j))), inv)
            self.assertEqual(bw.binary_discriminant_rank, bw.rank // 2)

    def test_large_bw_and_invalid(self):
        b = BarnesWall(30, True)
        self.assertEqual(b.rank, 2**30)
        self.assertEqual(b.determinant_exponent, 29 * 2**29)
        self.assertEqual(b.gram_entry(0, 0), 2**30)
        self.assertEqual(b.gram_entry(0, b.rank-1), 2**15)
        self.assertEqual(b.basis_entry(b.rank-1, 0), 2**15)
        self.assertEqual(b.basis_entry(b.rank-1, 1), 0)
        self.assertEqual(b.binary_discriminant_rank, 2**29)
        for f in (b.basis, b.materialize, b.det_squared, lambda: b.encode(())):
            with self.assertRaises(ValueError):
                f()
        for level in (-1, True, 4097):
            with self.assertRaises(ValueError):
                BarnesWall(level)
        with self.assertRaises(ValueError):
            BarnesWall(3, True).binary_lattice()
        with self.assertRaises(ValueError):
            BarnesWall(2).binary_lattice()
        with self.assertRaises(ValueError):
            BarnesWall(1).decode((1, 0))
        with self.assertRaises(ValueError):
            BarnesWall(1).contains((1.0, 1))
        with self.assertRaises(IndexError):
            b.gram_entry(-1, 0)


if __name__ == "__main__":
    unittest.main()
