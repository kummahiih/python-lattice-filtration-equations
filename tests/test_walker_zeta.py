"""Independent checks for the determinant and observation experiments."""
from fractions import Fraction as F
from itertools import combinations
import unittest

from sympy import Matrix, diag

from lattice_filtration_equations.port_lattices import port_lattice
from lattice_filtration_equations.walker_zeta import (
    SQUARE, denominator, quadratic_data, reconstruct, returns, square_flag, transition,
)
from lattice_filtration_equations import walker_observations as obs


class Connections(unittest.TestCase):
    def test_return_and_port_switch(self):
        p = transition(4, SQUARE)
        self.assertEqual(denominator(p), (1, 0, -1, 0, 0))
        for i in range(4):
            self.assertEqual(returns(p, i, 8), (1, 0, F(1, 2), 0, F(1, 2),
                                               0, F(1, 2), 0, F(1, 2)))
        self.assertEqual(denominator(p, (0, 2)), (1, 0, 0))
        self.assertEqual(denominator(p, (0, 1)), (1, 0, F(-1, 4)))
        self.assertEqual(square_flag((0, 2)), (2, (1, 0, -1, 0), (2, 4)))
        self.assertEqual(square_flag((0, 1)), (3, (1, 1, 1, 1), (4, 5)))

    def test_parallel_edges_and_direct_powers(self):
        edges = [(0, 2, 2), (2, 0, 3), (0, 1, 2), (3, 1, 3), (3, 2, 1)]
        p = transition(4, edges)
        data = quadratic_data(p)
        for i in range(4):
            self.assertEqual(returns(p, i, 10), tuple(F((p**k)[i, i]) for k in range(11)))
        for b in ((2, 0), (0,), (3, 2), (3, 2, 1, 0)):
            self.assertEqual(reconstruct((7, 5, 6, 4), data, b), port_lattice(4, b, edges))
        self.assertEqual(denominator(p, range(4)), (1,))

    def test_renewal(self):
        # Branch at zero. The remaining rows traverse private deterministic paths.
        p = Matrix.zeros(9)
        for path in ((0, 1, 2, 3, 0), (0, 4, 5, 6, 7, 8, 0)):
            for a, b in zip(path, path[1:]):
                p[a, b] = F(1, 2) if a == 0 else 1
        self.assertEqual(denominator(p), (1, 0, 0, 0, F(-1, 2), 0, F(-1, 2), 0, 0, 0))
        self.assertEqual(returns(p, 0, 12)[12], F(3, 8))
        self.assertEqual((p**12)[0, 0], F(3, 8))

    def test_controls(self):
        p = transition(4, SQUARE)
        data = quadratic_data(p)
        # Uniformly shifting the coefficients preserves all pair differences.
        for bad in ({k: x+1 for k, x in data.items()}, {**data, (): F(-7, 8)},
                    {**data, (): -1.0}, {k: v for k, v in data.items() if k != (0, 3)}):
            with self.assertRaises(ValueError):
                reconstruct((2,)*4, bad, (0, 2))
        with self.assertRaises(ValueError):
            reconstruct((8, 2, 2, 2), data, (0, 1))
        with self.assertRaises(ValueError):
            denominator(p, (0, 0))
        with self.assertRaises(ValueError):
            returns(p, 0, -1)
        with self.assertRaises(ValueError):
            transition(3, [(0, 1, 1)])
        with self.assertRaises(ValueError):
            transition(3, [(0, 1, 1), (1, 2, 0.5)])

    def test_direction_is_lost(self):
        p = Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
        self.assertNotEqual(p, p.T)
        for i in range(4):
            for gone in combinations(range(3), i):
                self.assertEqual(denominator(p, gone), denominator(p.T, gone))


class ObservationBounds(unittest.TestCase):
    def test_witnesses(self):
        early, pair, late = obs.fixed_starts()
        self.assertTrue(F(61, 1000)**2 < early < F(62, 1000)**2)
        self.assertTrue(F(503, 10000)**2 < pair < F(504, 10000)**2)
        self.assertTrue(F(508, 10000)**2 < late < F(509, 10000)**2)
        self.assertFalse(obs._positive_definite([[1, 2], [2, 1]]))
        self.assertFalse(obs._positive_definite([[1, -1], [-1, 1]]))
        with self.assertRaises(ArithmeticError):
            obs._mask_test(obs._difference(34, obs.KARATE, 5), [1000]*34, 17, F(1))

    def test_independent_quadratic_form(self):
        edges = [(i, j, 1) for i, j in obs.KARATE]
        # Independent direct transition for the 34 vertices outside the port API.
        p = Matrix.zeros(34)
        for i, j, _ in edges:
            p[i, j] = p[j, i] = 1
        d = [sum(p.row(i)) for i in range(34)]
        p = diag(*d).inv()*p
        r = p**5-p**6
        actual = obs._difference(34, obs.KARATE, 5)
        self.assertEqual(Matrix(actual[2]), actual[1]*r)
        self.assertEqual(Matrix(obs._contrast_matrix(actual)), actual[1]**2 *
                         (100*r.T*diag(*d)*r-diag(*d)))
        # Retaining every sensor allows a strong contrast at step 5.
        self.assertFalse(obs._mask_test(actual, [1000]*34, 34, F(1)))

    def test_exhaustive_small_graph(self):
        # No pruning or moment bound here. Count all 6,435 principal submatrices.
        a = obs._contrast_matrix(obs._difference(15, obs.FLORENCE, 2))
        counts = [obs._inertia([[a[i][j] for j in live] for i in live])
                  for live in combinations(range(15), 8)]
        self.assertEqual((len(counts), min(counts)), (6435, 4))
        for mode in (False, True):
            self.assertEqual(obs.second_step("florence", mode)[:3], (10, 4, 6435))

    def test_large_graph(self):
        self.assertEqual(obs.second_step("karate")[:3], (11, 4, 2333606220))


if __name__ == "__main__":
    unittest.main()
