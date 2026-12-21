"""Truth tables for count vectors encoded as flat category selections."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import unittest

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.count_equations import count_equation
from lattice_filtration_equations.discard_roots import ForcedRoot
from lattice_filtration_equations.filter_arrows import sieve_network
from lattice_filtration_equations.population_counts import PopulationCounts
from lattice_filtration_equations.rounded_roots import recover_rounded
from lattice_filtration_equations.semantics import context_equal


def thresholds(labels, counts):
    return frozenset((v, k) for v, h in zip(labels, counts) for k in range(1, h + 1))


class CountEquationTests(unittest.TestCase):
    def check_truth_table(self, eq, expected):
        f = eq.frame
        with self.assertRaises(ValueError):
            eq.decode(("outside",))
        with self.assertRaises(ValueError):
            eq(Frame(f.labels).C())
        for size in range(len(f.labels) + 1):
            for selection in map(frozenset, combinations(f.labels, size)):
                result = eq(f.C(*selection))
                state = f.state(result)
                self.assertFalse(state.sources or state.sinks or state.passes)
                self.assertEqual(context_equal(result, f.C()), selection in expected)
                if selection in expected:
                    self.assertEqual(eq.decode(selection), expected[selection])
                else:
                    with self.assertRaises(ValueError):
                        eq.decode(selection)

    def check_encodings(self, frame, rows, vectors):
        self.assertEqual({row.counts for row in rows}, set(vectors))
        eq = count_equation(frame, iter(rows))
        limits = [max([1] + [v[i] for v in vectors]) for i in range(len(frame.labels))]
        self.assertEqual(eq.frame.universe, thresholds(frame.labels, limits))
        self.check_truth_table(eq, {thresholds(frame.labels, v): v for v in vectors})

        steps = count_equation(frame, reversed(rows), encoding="steps")
        self.assertEqual(steps.frame.labels, tuple(range(1, max(2, len(vectors)))))
        self.check_truth_table(steps, {frozenset(range(1, i + 1)): v
                                       for i, v in enumerate(sorted(vectors))})

    def test_sieve_counts_ignore_population(self):
        sieve = sieve_network(12, [3])
        args = sieve.frame, sieve.prefixes, (Fraction(1, 25),) * 2
        rows = list(recover_rounded(*args, max_population=50))
        self.assertEqual(len(rows), 12)
        self.check_encodings(sieve.frame, rows, [(1, 1), (2, 2)])
        rows = list(recover_rounded(*args, max_population=50, quotient=((3, "R"), 9)))
        self.assertEqual(len(rows), 6)
        self.check_encodings(sieve.frame, rows, [(2, 2)])

    def test_empty_and_zero_are_different(self):
        f = Frame("ab")
        for exhaustive, vectors in ((True, []), (False, [(0, 0)])):
            rows = recover_rounded(f, ("", "ab"), (0, 0), max_population=4,
                                   exhaustive=exhaustive)
            self.check_encodings(f, list(rows), vectors)

    def test_distinct_counts_with_the_same_readings(self):
        f = Frame("ba")
        rows = recover_rounded(f, ("", "a", "ab"), (0, 0), max_population=7, scale=1)
        self.check_encodings(f, list(rows), [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)])

    def test_two_blocks_preserve_medians_even_at_different_populations(self):
        f = Frame("abc")
        for first in ("a", "ab"):
            for scale in (1, 2, 3, 5):
                grid = [Fraction(t, scale) for t in range(scale + 1)]
                for x, y in combinations_with_replacement(grid, 2):
                    readings = (x,) * len(first) + (y,) * (3 - len(first))
                    for exhaustive in (False, True):
                        rows = recover_rounded(f, ("", first, "abc"), readings,
                                               max_population=12, scale=scale,
                                               exhaustive=exhaustive)
                        counts = {row.counts for row in rows}
                        for triple in combinations(counts, 3):
                            median = tuple(sorted(c)[1] for c in zip(*triple))
                            self.assertIn(median, counts, (readings, triple))

    def test_majority_obstruction_and_step_encoding(self):
        f = Frame("abc")
        rows = list(recover_rounded(f, ("", "a", "ab", "abc"), (0, 0, 1),
                                    max_population=8, scale=1, exhaustive=True))
        vectors = sorted({row.counts for row in rows})
        self.assertEqual(len(vectors), 16)
        with self.assertRaises(ForcedRoot) as caught:
            count_equation(f, rows, encoding="threshold")
        witnesses = [(0, 3, 5), (1, 2, 5), (1, 3, 4)]
        self.assertTrue(set(witnesses) <= set(vectors))
        self.assertEqual(set(caught.exception.witnesses),
                         {thresholds(f.labels, v) for v in witnesses})
        self.assertEqual(caught.exception.forced, thresholds(f.labels, (1, 3, 5)))
        self.assertNotIn((1, 3, 5), vectors)

        eq = count_equation(f, rows, encoding="steps")
        c = eq.frame.C
        for i, counts in enumerate(vectors):
            prefix = tuple(range(1, i + 1))
            self.assertTrue(context_equal(eq(c(*prefix)), c()))
            self.assertEqual(eq.decode(prefix), counts)
        self.assertFalse(context_equal(eq(c(2)), c()))
        with self.assertRaises(ValueError):
            eq.decode((2,))
        with self.assertRaises(ValueError):
            eq(c(1) * c(2))

    def test_invalid_counts_and_encoding(self):
        f = Frame("ab")
        for counts in ((1,), (-1, 1), (False, 1), (0, 1.0)):
            with self.assertRaises(ValueError):
                count_equation(f, [PopulationCounts(2, counts, (0, 1))])
        with self.assertRaises(ValueError):
            count_equation(f, [], encoding="unknown")
        with self.assertRaises(ValueError):
            count_equation(Frame(()), [])


if __name__ == "__main__":
    unittest.main()
