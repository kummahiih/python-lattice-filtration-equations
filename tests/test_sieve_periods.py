"""Cross-check the examples without the CRT parametrization of the supports."""
import unittest

from sympy import Matrix, Poly, Symbol, cyclotomic_poly

from lattice_filtration_equations.quantum_sieve import gram_failures
from lattice_filtration_equations.sieve_periods import (
    crossing_matrix, example, failed_moments,
)


def least_factor(n):
    return next((p for p in (2, 3, 5, 7, 11) if n % p == 0), None)


class SievePeriodsTests(unittest.TestCase):
    def test_exact_supports_and_moments(self):
        for q, weighted, flat in ((5, 180, 180), (7, 420, 630), (11, 2310, 6930)):
            for mode, dimension in ((False, weighted), (True, flat)):
                with self.subTest(q=q, flat=mode):
                    n, u, v = example(q, flat=mode)
                    self.assertEqual(n, dimension)
                    for p, w in ((3, u), (q, v)):
                        self.assertEqual(set(w), {i for i in range(n) if least_factor(i) == p})
                        if mode:
                            self.assertTrue(all(len(a) == 1 for a in w.values()))
                    self.assertEqual(failed_moments(n, u, v), ())

    def test_independent_flat_gram(self):
        for q in (5, 7):
            n, u, v = example(q, flat=True)
            words = tuple({i: a[0] for i, a in w.items()} for w in (u, v))
            self.assertEqual(gram_failures(n, words), ())

    def test_golden_weights_and_crossings(self):
        n, u, v = example(7)
        self.assertEqual([x for x in v if x < 210 and x-2 in u], [77, 119, 161, 203])
        self.assertEqual([x for x in v if x < 210 and x+2 in u], [7, 49, 91, 133])
        self.assertEqual(v[119], (294, 126))
        # Independently reduce every nontrivial overlap modulo Φ₄₂₀.
        x = Symbol("x")
        phi = Poly(cyclotomic_poly(n, x), x)
        for i, source in enumerate((u, v)):
            for j, target in enumerate((u, v)):
                for h in range(-2, 3):
                    pairs = [(r, a, b) for r, aa in source.items()
                             for b in target.get((r+h) % n, ()) for a in aa]
                    for d in range(-2, 3):
                        if not pairs or (i == j and h == d == 0):
                            continue
                        value = sum(x**((a-b+d*r) % n) for r, a, b in pairs)
                        self.assertTrue(Poly(value, x).rem(phi).is_zero)

    def test_perturbations(self):
        n, u, v = example(7)
        # With flat magnitudes d=2 distinguishes the two logical words.
        flat = {x: (0,) if x < 210 else (210,) for x in v}
        bad = failed_moments(n, u, flat)
        self.assertIn((1, 1, 0, 2), bad)
        self.assertNotIn((0, 0, 0, 2), bad)
        v[77] = (210,)
        self.assertIn((0, 1, 2, 0), failed_moments(n, u, v))
        n, u, v = example(11)
        v[11] = (0,)
        self.assertIn((0, 1, 2, 0), failed_moments(n, u, v))

    def test_crossing_lattice(self):
        for q, size in ((5, 1), (7, 4), (11, 24)):
            for cells in range(1, 4):
                matrix = crossing_matrix(q, cells)
                self.assertEqual(matrix.cols, size*cells)
                self.assertEqual(matrix.cols - matrix.rank(), size-1 if cells == 3 else 0)
        diffs = Matrix([[1, 0, 0], [-1, 1, 0], [0, -1, 1], [0, 0, -1]])
        basis = Matrix.vstack(diffs, diffs, diffs)
        self.assertTrue((crossing_matrix(7, 3)*basis).is_zero_matrix)
        gram = basis.T*basis
        self.assertEqual(gram, Matrix([[6, -3, 0], [-3, 6, -3], [0, -3, 6]]))
        self.assertEqual(gram.det(), 108)

    def test_invalid_inputs(self):
        for bad in (6, 7.0, False):
            with self.assertRaises(ValueError):
                example(bad)
        with self.assertRaises(ValueError):
            example(7, flat=1)
        with self.assertRaises(ValueError):
            crossing_matrix(7, 0)
        for w in ({}, {1: ()}, {1: (1, 4)}, {1: (6,)}, {6: (0,)}, {1: (0.0,)}):
            with self.assertRaises(ValueError):
                failed_moments(6, {0: (0,)}, w)


if __name__ == "__main__":
    unittest.main()
