"""CCXI. Recheck the small examples, the full counts and certificate failures."""
from collections import Counter
from itertools import combinations
from math import comb
import unittest

from lattice_filtration_equations.tensor_filters import census as square_census
from lattice_filtration_equations.tensor_subgrids import Certificate, census, decide, subgrids

SMALL = ((1, 2, 7, 9), (3, 5, 8, 10), (4, 6, 11, 12))
LARGE = ((1, 2, 5, 7), (3, 4, 6, 8), (9, 11, 13, 14), (10, 12, 15, 16))
TIED = ((1, 2, 3, 5), (4, 5, 6, 7), (7, 8, 9, 10), (8, 9, 10, 11))


def count_by_merging(n, m):
    """Refine ties in increasing row order, then choose which cuts to remove."""
    counts = Counter()

    def extend(widths, previous, mergeable):
        if widths[-1] == m:
            for k in range(mergeable+1):
                counts[n*m-k] += comb(mergeable, k)
            return
        for i, j in enumerate(widths):
            if j == m or (i and widths[i-1] <= j):
                continue
            can_merge = previous is not None and previous[0] < i and previous[1] > j
            extend(widths[:i]+(j+1,)+widths[i+1:], (i, j), mergeable+can_merge)
    extend((0,)*n, None, 0)
    return counts


class TensorSubgridTests(unittest.TestCase):
    def assert_locally_possible(self, table, height, width):
        parts = list(subgrids(table, height, width))
        self.assertEqual(len(parts), comb(len(table), height)*comb(len(table[0]), width))
        for sub in parts:
            result = decide(sub)
            self.assertIsNotNone(result.weights)
            self.assertTrue(result.verify(sub))

    def test_strict_and_tied_counterexamples(self):
        for table in (SMALL, LARGE, TIED):
            result = decide(table)
            self.assertIsNone(result.weights)
            self.assertEqual(len(result.arrows), 4)
            self.assertTrue(result.verify(table))
            self.assert_locally_possible(table, 3, 3)
            if len(table) == 4:
                self.assert_locally_possible(table, 3, 4)
                self.assert_locally_possible(table, 4, 3)
            self.assertTrue(decide(tuple(zip(*table))).verify(tuple(zip(*table))))

    def test_published_deletion_witnesses(self):
        cases = [
            (SMALL, 1, [((0, 1, 4), (0, 5, 7)), ((0, 3, 4), (0, 2, 7))]),
            (LARGE, 0, [((0, 8, 10), (0, 3, 6, 7)), ((0, 2, 10), (0, 1, 4, 7))]),
            (LARGE, 1, [((0, 1, 8, 11), (0, 4, 6)), ((0, 3, 10, 11), (0, 2, 6))]),
        ]
        for table, axis, witnesses in cases:
            for drop in range(4):
                rows, cols = witnesses[drop//2]
                times = [t for i, row in enumerate(table) for j, t in enumerate(row)
                         if (i, j)[axis] != drop]
                scores = [x+y for x in rows for y in cols]
                self.assertEqual(len(times), len(scores))
                for i, j in combinations(range(len(times)), 2):
                    self.assertEqual(times[i] < times[j], scores[i] < scores[j])
                    self.assertNotEqual(scores[i], scores[j])

    def test_every_ccx_answer(self):
        for times, weights in square_census().items():
            table = (times[:3], times[3:6], times[6:])
            result = decide(table)
            self.assertEqual(result.weights is None, weights is None)
            self.assertTrue(result.verify(table))

    def test_full_census(self):
        # Counts ordered by rejection on 3x3, rectangle, transversal, then success.
        expected = {
            (3, 4): ((2596, 150, 0, 1847), (159, 8, 0, 295)),
            (4, 4): ((635428, 20316, 5040, 72179), (16432, 716, 216, 6660)),
        }
        for (n, m), (all_flags, strict) in expected.items():
            counts = census(n, m)
            totals, stages = Counter(), Counter()
            for (last, reason), v in counts.items():
                totals[reason] += v
                stages[last] += v
            reasons = ("3x3", "rectangle", "transversal", None)
            self.assertEqual(tuple(totals[r] for r in reasons), all_flags)
            self.assertEqual(tuple(counts[n*m, r] for r in reasons), strict)
            self.assertEqual(stages, count_by_merging(n, m))
        self.assertEqual(census(4, 3), census(3, 4))

    def test_replay_rejects_bad_certificates(self):
        good = ((1, 2, 3, 4), (2, 3, 4, 5), (3, 4, 5, 6))
        ok = decide(good)
        self.assertTrue(ok.verify(good))
        self.assertFalse(ok.verify(SMALL))
        arrows = decide(SMALL).arrows
        self.assertFalse(Certificate(arrows=arrows[:-1]).verify(SMALL))
        self.assertFalse(Certificate(arrows=tuple((b, a) for a, b in arrows)).verify(SMALL))
        self.assertFalse(Certificate(arrows=(((1, 2), (2, 1)), ((2, 1), (1, 2)))).verify(good))
        self.assertFalse(Certificate().verify(good))

    def test_reject_bad_orders(self):
        for table in ((), SMALL[:2], SMALL + ((1, 2),), ((True, 2, 3, 4),) + SMALL[1:],
                      ((1, 2, 3),)*3, ((1, 2, 3), (2, 3, 4), (3, 4, 6))):
            with self.assertRaises(ValueError):
                decide(table)
        with self.assertRaises(ValueError):
            tuple(subgrids(SMALL, 4, 3))
