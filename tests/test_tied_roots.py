"""CCVI. Test recovery against undirected edges and separate error channels."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys
import unittest

from lattice_filtration_equations import tied_roots as ties


def edge_counts(limit):
    """Count each edge at the larger endpoint, then accumulate by cutoff."""
    counts = [0] * (limit + 1)
    for divisor in range(1, limit // 2 + 1):
        for vertex in range(2 * divisor, limit + 1, divisor):
            counts[vertex] += 1
    for vertex in range(1, limit + 1):
        counts[vertex] += counts[vertex - 1]
    return counts


class TiedRootTests(unittest.TestCase):
    def test_complete_inverse_against_direct_edges(self):
        counts = edge_counts(500)
        self.assertEqual([ties.edges(x) for x in range(len(counts))], counts)
        # One independent harmonic certificate covers the whole grid.
        # The oracle never uses the block parameterization or square windows.
        m = 24
        twice_h = sum(F(2, d) for d in range(1, m + 1))
        for n in range(3, 26, 2):
            by_cutoff = {x: F(x // n, 4 * counts[x])
                         for x in range(2 * n, len(counts)) if x // n % 2 == 0}
            roots = {q for x, q in by_cutoff.items() if x <= 160}
            roots.update(F(1, b) for b in range(1, 16 * n + 1))
            for q in sorted(roots):
                slope = twice_h - 1 - 1 / (4 * n * q)
                self.assertGreater(slope, 0)
                cap = (m * m + 2 * m - twice_h) // slope
                self.assertLess(cap, len(counts))
                expected = [x for x, root in by_cutoff.items() if x <= cap and root == q]
                for mode in ("auto", "segment", "blocks"):
                    self.assertEqual(ties.recover(n, q, mode=mode), expected, (n, q, mode))
                w, target = ties.params(n, q)
                for x in expected:
                    k, r = divmod(x, w)
                    self.assertLessEqual((counts[w] + w - target) * k + r, w)
                    self.assertTrue(ties.accepts(n, q, x))
                for x, y in zip(expected, expected[1:]):
                    self.assertGreaterEqual(y - x, w - n + 1)

    def test_certificates_and_skipped_targets(self):
        self.assertEqual(ties.params(3, F(1, 23)), (12, 23))
        self.assertEqual(ties.recover(3, F(1, 23)), [12])
        self.assertEqual(ties.recover(5, F(1, 46)), [12, 20])
        self.assertEqual(ties.harmonic_cap(F(3671, 474), 73), 5441)
        self.assertEqual(ties.recover(237, F(1, 7342)), [650, 1178, 3067, 4381, 4809, 5233])
        self.assertEqual(ties.recover(3, F(1, 120)), [51272, 51290, 51296])
        self.assertEqual(ties.recover(74047, F(1, 4115036)),
                         [182575, 345587, 655875, 1102195, 1247801,
                          1392221, 1535597, 1678041, 1819662, 2517608])

    def test_numerical_radius_and_bit_collisions(self):
        q = F(1, 36)
        self.assertEqual(ties.recover(3, q), [38, 42])
        for y in range(35, 46):
            self.assertEqual(ties.accepts(3, q, y), y in (38, 42))
            near = [x for x in (38, 42) if abs(y - x) <= 1]
            self.assertEqual(ties.correct(3, q, y), near[0] if near else None)
        self.assertIsNone(ties.correct(3, q, 40))
        self.assertEqual(ties.recover(5, F(1, 72)), [64, 80])
        self.assertEqual(64 ^ 80, 1 << 4)
        self.assertEqual(ties.tied(5, 80 ^ 1), F(1, 72 ^ 1))
        self.assertEqual(ties.recover(3, F(1, 16)), [6])
        self.assertEqual(ties.recover(3, F(1, 16 ^ 2)), [7])

    def test_minimax_against_complete_pairs(self):
        self.assertEqual(ties.best(5, [12, 20], ties_only=True), (1, 3))
        self.assertEqual(ties.best(5, [64, 80], ties_only=True), (1, 13))
        xs = [650, 1178, 3067, 4381, 4809, 5233]
        self.assertIsNone(ties.best(237, xs, ties_only=True))
        scores = []
        for j in range(3, min(xs) + 1, 2):
            if j != 237:
                cells = Counter(ties.pair(j, x) for x in xs)
                scores.append((max(cells.values()), j))
        self.assertEqual(list(ties.queries(237, xs)), scores)
        self.assertEqual(ties.best(237, xs), (1, 3))
        u, v = ties.pair(3, 64)
        self.assertEqual(1 / (u - v), 432)

    def test_rounding_and_endpoints(self):
        self.assertEqual(list(ties.interval(3, F(11, 200), F(13, 200))), [6, 7])
        lo, hi = F(1, 18), F(1, 16)
        self.assertEqual(list(ties.interval(3, lo, hi)), [7])
        self.assertEqual(list(ties.interval(3, lo, hi, left=False, right=True)), [6])
        with self.assertRaises(ValueError):
            list(ties.interval(3, 0, hi))

    def test_missing_inadmissible_empty_and_invalid(self):
        with self.assertRaises(ties.MissingReading):
            ties.recover(5, None)
        for n, x in ((4, 12), (5, 4), (5, 15)):
            with self.assertRaises(ties.InadmissibleRow):
                ties.tied(n, x)
        self.assertEqual(ties.recover(5, F(1, 44)), [])
        for bad in (True, 0, -1, 0.125):
            with self.assertRaises(ValueError):
                ties.recover(3, bad)
        with self.assertRaises(ValueError):
            ties.recover(5, F(1, 46), mode="approximate")
        with self.assertRaises(ValueError):
            ties.harmonic_cap(1, 1)
        for xs in ([], [12, 12], [12, 64]):
            with self.assertRaises(ValueError):
                ties.best(5, xs)

    def test_standalone_integrity_vectors(self):
        directory = Path(__file__).resolve().parents[1] / "paper" / "tied-roots"
        for name in ("integrity", "incidence"):
            with self.subTest(script=name):
                result = subprocess.run(
                    [sys.executable, "-I", "-S", "-B", name + ".py"],
                    cwd=directory, capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, 0, result.stderr)
                expected = (directory / (name + ".txt")).read_text(encoding="utf-8")
                self.assertEqual(result.stdout, expected)

    def test_example(self):
        example = Path(__file__).resolve().parents[1] / "paper" / "tied-roots" / "example.py"
        result = subprocess.run([sys.executable, "-B", str(example)], cwd=example.parent,
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        for cutoff in ("64", "80"):
            self.assertIn(cutoff, result.stdout)


if __name__ == "__main__":
    unittest.main()
