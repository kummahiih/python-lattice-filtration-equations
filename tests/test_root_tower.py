"""Exact controls for CXCV. Rebuild quotient metrics from the supplied flag."""
from fractions import Fraction as F
from itertools import product
from math import lcm
import unittest

from sympy import Matrix

from lattice_filtration_equations.filtration import canonical_filtration
from lattice_filtration_equations.probability_root import jump_filter, ranks, root_filter
from lattice_filtration_equations.root_tower import root_tower, weighted_tower, window_weights
import verify_root_tower as replay


class TowerTests(unittest.TestCase):
    def check_flag(self, tower):
        # A unimodular adapted basis certifies saturation at every stage.
        stages = tower.stages
        m = Matrix(stages[-1].basis)
        self.assertEqual(abs(m.det()), 1)
        gram = m * Matrix(tower.inclusion.source.gram) * m.T
        prev = None
        for s in stages[1:]:
            b = s.rank
            a = b - s.quotient_rank
            self.assertEqual(s.basis, stages[-1].basis[:b])
            self.assertEqual(gram[:b, :b].det(), s.det_squared)
            q = gram[a:b, a:b]
            if a:
                q -= gram[a:b, :a] * gram[:a, :a].inv() * gram[:a, a:b]
            self.assertEqual(q.det(), s.quotient_det_squared)
            if prev is not None:
                self.assertLess(prev.det()**q.rows, q.det()**prev.rows)
            if q.rows == 2:
                scale = lcm(*(int(x.q) for x in q))
                integral = tuple(tuple(int(x*scale) for x in row) for row in q.tolist())
                self.assertEqual(ranks(canonical_filtration(integral)), (0, 2))
            else:
                self.assertEqual(q.rows, 1)
            prev = q

    def test_from_marked_graph(self):
        # No valuation formula in the readout. Use the actual marked axes.
        X, T, d = 24, 8, 3
        flags = {N: root_filter(N) for N in range(3, 2*X)}
        def read(N, n):
            return 0 if N < n else flags[N].bit(n)
        rows = []
        for n in range(3, 2*X, 2):
            for x in range(X+1, 2*X):
                if n*T >= X and x % n == 0:
                    rows.append([read(x >> j, n) - read((x-1) >> j, n)
                                 for j in range(d)] + [-1])
        a = Matrix(rows)
        tower = root_tower(X, T, d)
        self.assertEqual(a.T * a, Matrix(tower.inclusion.source.gram))
        self.assertEqual(tower.effective, (F(320, 33), F(16, 5), F(1)))

    def test_weight_counts_and_full_window(self):
        for X in range(4, 101):
            for T in (2, F(5, 2), 3, 5, X):
                old = jump_filter(X, T)
                self.assertEqual(window_weights(X, T, 1), (len(old.odd), len(old.even)))
                if X < 24:
                    self.assertEqual(root_tower(X, T, 1).inclusion.source.gram, old.gram)
                for d in range(2, X.bit_length()):
                    expected = [0]*(d+1)
                    for n, x in old.odd | old.even:
                        k = x // n
                        level = 0
                        while level < d and k % 2 == 0:
                            k //= 2
                            level += 1
                        expected[level] += 1
                    if expected[-1]:
                        self.assertEqual(window_weights(X, T, d), tuple(expected))
                    else:
                        with self.assertRaises(ValueError):
                            window_weights(X, T, d)
            for d in range(1, X.bit_length()):
                if 3*(1 << d) < 2*X:
                    tower = root_tower(X, 1 << d, d)
                    self.assertEqual((tower.stop, tower.exit_kind), (1, "pair"))
                    self.assertEqual(ranks(tower.stages), (*range(d), d+1))
                    self.assertLessEqual(tower.ratio, 4)

    def test_congruence_and_cyclic_quotient(self):
        for d in (1, 2, 3, 4):
            t = root_tower(3 << d, 1 << d, d)
            b = Matrix(t.inclusion.matrix)
            self.assertEqual(abs(b.det()), 1 << d)
            inv = b.inv()
            for v in product((-1, 0, 1), repeat=d+1):
                residue = sum(x << (d-1-i) for i, x in enumerate(v[:-1])) + v[-1]
                self.assertEqual(all(x.q == 1 for x in inv * Matrix(v)),
                                 residue % (1 << d) == 0)
            self.assertEqual(max(x.q for x in inv[:, -1]), 1 << d)
            self.check_flag(t)

    def test_all_first_steps_and_boundary(self):
        for d in range(2, 6):
            A = 4**d
            for a, first in ((A-3, "contrast"), (A-2, "pair"), (A-1, "pair"),
                             (A, "pair"), (A+1, "axis")):
                m = 2*a + 1
                X = (1 << (d-1))*m + 1
                t = root_tower(X, F(X, m), d)
                self.assertEqual(t.weights[-2:], (a, 1))
                self.assertEqual(t.exit_kind if t.stop == d else "contrast", first)
                self.check_flag(t)
        t = root_tower(23, F(23, 11), 2)
        self.assertEqual(t.ratio, F(21, 5))
        self.assertEqual(ranks(t.stages), (0, 1, 2, 3))
        self.check_flag(t)
        self.assertEqual(ranks(root_tower(14, 8, 3).saturated_stages), (0, 2, 3, 4))
        self.assertEqual(root_tower(6, 2, 1).ratio, 4)

    def test_refinement_difference(self):
        def compare(X, T, d):
            coarse = root_tower(X, T, d)
            fine = root_tower(X, T, d+1)
            a, b = fine.weights[-2:]
            self.assertEqual(coarse.weights, fine.weights[:-2] + (a+b,))
            delta = F(fine.weights[0]*(a-b)**2, 4**d*a*b*(a+b))
            self.assertEqual(fine.ratio - coarse.ratio, delta)
            return coarse.ratio, fine.ratio

        self.assertEqual(compare(25, 9, 3), (F(115, 64), F(115, 64)))
        self.assertEqual(compare(23, F(23, 11), 1), (F(7, 3), F(21, 5)))
        for X in range(13, 35):
            for d in range(1, 4):
                if 3 * 2**(d+1) < 2*X:
                    compare(X, X, d)

    def test_artificial_weights(self):
        for w in ((1, 1), (5, 1), (6, 3, 3), (50, 20, 10, 4, 1),
                  (500, 300, 100, 19, 1), (1000, 500, 260, 140, 1)):
            t = weighted_tower(w)
            self.assertEqual(t.ratio <= 4, (t.stop, t.exit_kind) == (1, "pair"))
            self.check_flag(t)

    def test_replay(self):
        from pathlib import Path
        import subprocess
        import sys
        root = Path(replay.__file__).parent
        for script, transcript in (
                ("verify_root_tower.py", "expected-output.txt"),
                ("verify_observables.py", "expected-observables.txt")):
            with self.subTest(script=script):
                proc = subprocess.run([sys.executable, "-I", "-S", "-B", str(root / script)],
                                      capture_output=True, check=True)
                reference = root / "paper/root-tower" / transcript
                self.assertEqual(proc.stdout, reference.read_bytes())

    def test_preconditions(self):
        for args in ((4, 2, 2), (3, 2, 1), (4.0, 2, 1), (4, 2.0, 1),
                     (4, 1, 1), (10, 3, 0), (10, 3, True), (24, 8, 10**8)):
            with self.assertRaises(ValueError):
                root_tower(*args)
        for w in ((), (3,), (5, 0), (1, 2), (4, 3, 2), (2, True)):
            with self.assertRaises(ValueError):
                weighted_tower(w)
