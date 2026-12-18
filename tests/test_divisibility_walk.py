"""Independent finite controls for the divisibility-walk paper."""
from fractions import Fraction as F
from itertools import product
from math import lcm
import unittest

from sympy import Matrix, diag, eye

from lattice_filtration_equations.divisibility_walk import network, support
from lattice_filtration_equations.equations import filtration_equations


class WalkTests(unittest.TestCase):
    def test_category_arcs_and_stationarity(self):
        for n in (2, 3, 5, 6, 12, 16, 24, 32):
            with self.subTest(n=n):
                w = network(n)
                indices = range(1, n+1)
                arcs = {(i, j) for i in indices for j in indices
                        if i != j and (not i % j or not j % i)}
                self.assertEqual(w.arcs, arcs)
                self.assertEqual((w.term.sources, w.term.sinks), (set(indices), set(indices)))
                a = Matrix(n, n, lambda i, j: int((int(i)+1, int(j)+1) in arcs))
                d = Matrix([sum(row) for row in a.tolist()])
                self.assertEqual(w.degrees, tuple(d))
                self.assertEqual(d.T*diag(*d).inv()*a, d.T)
                for i in range(2, n+1):
                    prime = all(i % j for j in range(2, i))
                    self.assertEqual(w.degrees[i-1] == n//i, prime)

    def test_incidence_and_tensor_gram(self):
        # Rows indexed by arcs, columns by tail. Reversal exchanges the endpoints.
        w = network(8)
        arcs = sorted(w.arcs)
        a = Matrix([[int(i == j) for j in range(1, 9)] for i, _ in arcs])
        r = Matrix([[int((i, j) == (v, u)) for u, v in arcs] for i, j in arcs])
        self.assertEqual(r*r, eye(len(arcs)))
        self.assertEqual(a.T*r*a, Matrix([[int((i, j) in arcs)
                                         for j in range(1, 9)] for i in range(1, 9)]))
        pairs = Matrix([[int(i == u == j) for j in range(1, 9)]
                        for (i, _), (u, _) in product(arcs, repeat=2)])
        self.assertEqual(pairs.T*pairs, Matrix(w.lattice.gram))
        self.assertEqual(a.T*a, diag(*w.degrees))

    def test_filter_intersection_and_strict_inclusion(self):
        for n in range(2, 20):
            for i, j in product(range(1, n+1), repeat=2):
                a, b = support(n, i), support(n, j)
                self.assertEqual(b < a, i != j and not j % i)
                self.assertEqual(a & b, support(n, lcm(i, j)))
        w = network(12)
        for i, j in ((2, 3), (2, 4), (5, 9), (3, 3), (1, 23)):
            p, q = w.projector(i), w.projector(j)
            self.assertEqual(p.then(q), q.then(p))
            self.assertEqual(p.then(q), w.projector(lcm(i, j)))
            self.assertEqual(p.then(p), p)
        self.assertEqual(w.ranks(13), (0,)*len(w.stages))
        self.assertEqual(w.mass(13), 0)

    def test_stage_data_and_loss_of_information(self):
        w = network(12)
        self.assertEqual(w.blocks(), ((1, (7, 11)), (2, (5, 9)), (3, (8, 10)),
                                       (4, (3, 4, 6)), (5, (12,)), (6, (2,)), (11, (1,))))
        self.assertEqual(w.ranks(2), (0, 0, 0, 2, 4, 5, 6, 6))
        self.assertEqual(w.ranks(5)[2], 1)  # cuts the equal-degree block (5,9)
        self.assertEqual(w.ranks(5)[1], 0)
        self.assertEqual(len(filtration_equations(w.stages).chain_edges), 7)
        self.assertNotEqual(w.projector(5), w.projector(9))
        self.assertEqual(w.mass(1), 1)
        self.assertEqual(w.mass(2), F(111, 258))
        self.assertEqual(w.mass(3), F(61, 258))
        self.assertEqual(w.mass(6), F(41, 258))
        self.assertEqual(w.covariance(2, 3), F(423, 7396))
        self.assertEqual(network(3).covariance(2, 3), -F(1, 36))

    def test_same_flag_different_law(self):
        for n in (2, 6, 11, 12):
            w = network(n)
            for k in (1, 2, 3, 4):
                v = network(n, k)
                self.assertEqual([s.basis for s in w.stages], [s.basis for s in v.stages])
                for s, (d, axes) in zip(v.stages[1:], v.blocks()):
                    self.assertEqual(s.quotient_det_squared, d**(k*len(axes)))
                weights = [d**k for d in v.degrees]
                for m in range(1, n+2):
                    self.assertEqual(v.mass(m), F(sum(weights[m-1::m]), sum(weights)))
        self.assertNotEqual(network(12, 2).mass(2), network(12, 3).mass(2))

    def test_reject_invalid_parameters(self):
        for n in (0, 1, True, 2.0, 33):
            with self.assertRaises(ValueError):
                network(n)
        w = network(2)
        for bad in (0, -1, True, 1.5, "2"):
            with self.assertRaises(ValueError):
                network(3, bad)
            with self.assertRaises(ValueError):
                w.mass(bad)
            with self.assertRaises(ValueError):
                w.covariance(1, bad)


if __name__ == "__main__":
    unittest.main()
