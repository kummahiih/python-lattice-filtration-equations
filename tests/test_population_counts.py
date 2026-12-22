"""Independent finite inverse checks for the uniform ticket experiment."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd
import unittest

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.filter_arrows import sieve_network
from lattice_filtration_equations.filtration_words import experiment, read_word
from lattice_filtration_equations.population_counts import recover_counts


class PopulationCountTests(unittest.TestCase):
    def test_all_three_label_populations_through_nine(self):
        # Enumerate counts directly, including spare outcomes, without using
        # a denominator formula or the ticket constructor as the oracle.
        f = Frame("cab")
        observed = defaultdict(dict)
        sizes = range(1, 10)
        for m in sizes:
            for counts in product(range(m + 1), repeat=3):
                if sum(counts) <= m:
                    roots = tuple(Fraction(h, m) for h in counts)
                    observed[roots][m] = counts
        self.assertEqual(sum(map(len, observed.values())), 714)
        self.assertEqual(len(observed), 607)

        for roots, possible in observed.items():
            thresholds = sorted(set(roots))
            stages = [set()] + [{v for v, r in zip(f.labels, roots) if r <= t}
                                for t in thresholds]
            family = recover_counts(f, stages, roots)
            self.assertEqual(family.minimum.population, min(possible))
            self.assertEqual(family.minimum, family.at_population(min(possible)))
            if sum(roots) == 1:
                self.assertEqual(recover_counts(f, stages, roots, exhaustive=True), family)
            else:
                with self.assertRaises(ValueError):
                    recover_counts(f, stages, roots, exhaustive=True)
            for m in sizes:
                if m not in possible:
                    with self.assertRaises(ValueError):
                        family.at_population(m)
                    continue
                counts = possible[m]
                result = family.at_population(m)
                self.assertEqual((result.population, result.counts), (m, counts))
                self.assertEqual(result.unlabelled, m - sum(counts))
                spare = m - sum(counts)
                self.assertEqual(family.with_unlabelled(spare), result if spare else None)
                self.assertEqual(gcd(m, *counts), m // family.minimum.population)
                levels = [0] + sorted(set(counts))
                weights = tuple(b - a for a, b in zip(levels, levels[1:]))
                self.assertEqual(result.weights, weights)
                for v, h in zip(f.labels, counts):
                    expected = result if h else None
                    self.assertEqual(family.with_squared_length(v, 1 + h), expected)
                    q = (1 + h) ** counts.count(h)
                    self.assertEqual(family.with_quotient(v, q), expected)

    def test_chapter_examples_and_ticket_replay(self):
        f = Frame("abcd")
        word = read_word(f, "abcdb")
        for size, counts, spare in ((7, (1, 2, 2, 2), 0), (46, (0, 1, 1, 1), 43)):
            roots = tuple(Fraction(h, size) for h in counts)
            family = recover_counts(f, word.stages, roots, exhaustive=(spare == 0))
            least = family.minimum
            self.assertEqual((least.population, least.counts, least.unlabelled),
                             (size, counts, spare))
            twice = family.at_population(2 * size)
            self.assertEqual(twice.unlabelled, 2 * spare)
            model = experiment(f, word.stages, weights=twice.weights,
                               population=twice.population)
            self.assertEqual(model.counts, tuple(2 * h for h in counts))
            self.assertEqual(model.probability_roots, roots)
            self.assertEqual(model.network.prefixes, word.stages)
            self.assertEqual(family.with_squared_length("b", Fraction(model.gram[1][1])),
                             twice)
        with self.assertRaises(ValueError):
            recover_counts(f, word.stages, (0,) + (Fraction(1, 46),) * 3, exhaustive=True)

    def test_one_draw_sieve_with_zero_and_unlabelled_outcomes(self):
        axes = ((7, "D"), (7, "R"), (5, "R"), (5, "D"))
        sieve = sieve_network(12, [5, 7], frame=Frame(axes))
        family = recover_counts(sieve.frame, sieve.prefixes, sieve.probability_roots)
        self.assertEqual(sieve.mass, 46)
        self.assertIsNone(family.with_squared_length(axes[0], 1))
        with self.assertRaises(ValueError):
            family.with_squared_length(axes[0], 2)
        for k in (1, 2, 10**80 + 1):
            actual = family.with_unlabelled(43 * k)
            self.assertEqual((actual.population, actual.counts), (46 * k, (0, k, k, k)))
            self.assertEqual(family.with_squared_length(axes[1], 1 + k), actual)
            self.assertEqual(family.with_quotient(axes[2], (1 + k)**3), actual)
        for impossible in (0, 1, 42, 44, 43 * 10**80 + 1):
            with self.assertRaises(ValueError):
                family.with_unlabelled(impossible)

    def test_unlabelled_extremes(self):
        f = Frame("ab")
        full = recover_counts(f, ("", "ab"), (Fraction(1, 2),) * 2)
        empty = recover_counts(f, ("", "ab"), (0, 0))
        self.assertIsNone(full.with_unlabelled(0))
        with self.assertRaises(ValueError):
            full.with_unlabelled(1)
        self.assertEqual(empty.with_unlabelled(27), empty.at_population(27))
        for invalid in (0, -1, True, 1.0, Fraction(1, 2)):
            with self.assertRaises(ValueError):
                empty.with_unlabelled(invalid)

    def test_sieve_population_is_not_minimal(self):
        sieve = sieve_network(12, [3])
        roots = sieve.roots(3)
        self.assertEqual(roots, (Fraction(1, 23),) * 2)
        self.assertEqual(sieve.probability_roots, roots)
        family = recover_counts(sieve.frame, sieve.prefixes, sieve.probability_roots)
        self.assertEqual(family.minimum.population, 23)
        q = sieve.equations.stages["L1"].quotient_det_squared
        self.assertEqual(q, 9)
        actual = family.with_quotient((3, "R"), q)
        self.assertEqual((actual.population, actual.counts), (sieve.mass, (2, 2)))
        self.assertEqual(actual.unlabelled, 42)

    def test_sieve_counts_follow_the_frame(self):
        for cutoff, arrivals, draws, population, counts in (
            (12, [7], 1, 46, {7: (1, 0)}),
            (15, [3, 5, 7], 1, 60, {3: (3, 2), 5: (2, 1), 7: (1, 1)}),
            (12, [5, 7], 2, 46**2, {5: (2, 2), 7: (1, 0)}),
        ):
            first = sieve_network(cutoff, arrivals, draws=draws)
            reverse = Frame(reversed(first.frame.labels))
            for net in (first, sieve_network(cutoff, arrivals, draws=draws, frame=reverse)):
                with self.subTest(labels=net.frame.labels, draws=draws):
                    for n, pair in counts.items():
                        self.assertEqual(net.roots(n), tuple(Fraction(h, population) for h in pair))
                    expected = tuple(counts[n][int(side == "D")] for n, side in net.frame.labels)
                    family = recover_counts(net.frame, net.prefixes, net.probability_roots)
                    self.assertEqual(family.at_population(population).counts, expected)

    def test_external_roots_and_quotient_without_sieve(self):
        frame = Frame(((3, "R"), (3, "D")))
        family = recover_counts(frame, ((), frame.labels), (Fraction(1, 23),) * 2)
        self.assertEqual(family.minimum.population, 23)
        recovered = family.with_quotient((3, "R"), 9)
        self.assertEqual((recovered.population, recovered.counts), (46, (2, 2)))

    def test_joint_denominators_and_incompatible_measurements(self):
        f = Frame("cab")
        roots = (Fraction(1, 4), Fraction(1, 6), Fraction(1, 6))
        family = recover_counts(f, reversed(("", "ab", "abc")), iter(roots))
        self.assertEqual(family.minimum.population, 12)
        self.assertEqual(family.minimum.counts, (3, 2, 2))
        self.assertEqual(family.minimum.weights, (2, 1))
        # A count of one for a gives M = 6, which would split c's tickets.
        for method, reading in ((family.with_squared_length, 2), (family.with_quotient, 4)):
            with self.assertRaises(ValueError):
                method("a", reading)
            with self.assertRaises(ValueError):
                method("unknown", 9)
            for value in (0, -1, 1, 9.0, Fraction(19, 2)):
                with self.assertRaises(ValueError):
                    method("a", value)
        with self.assertRaises(ValueError):
            family.with_quotient("b", 10)
        for value in (0, -12, 6, 12.0):
            with self.assertRaises(ValueError):
                family.at_population(value)

    def test_zero_block_and_large_scale(self):
        f = Frame("ab")
        family = recover_counts(f, ("", "ab"), (0, 0))
        self.assertEqual(family.minimum.population, 1)
        self.assertEqual(family.at_population(27).unlabelled, 27)
        self.assertIsNone(family.with_quotient("a", 1))
        with self.assertRaises(ValueError):
            family.at_population(True)
        with self.assertRaises(ValueError):
            family.with_squared_length("a", True)
        with self.assertRaises(ValueError):
            family.with_squared_length("b", 2)
        with self.assertRaises(ValueError):
            family.with_quotient("b", 4)
        huge = 10**80 + 1
        family = recover_counts(f, ("", "ab"), (Fraction(1, 2),) * 2)
        recovered = family.with_quotient("b", (1 + huge)**2)
        self.assertEqual((recovered.population, recovered.counts), (2 * huge, (huge, huge)))
        with self.assertRaises(ValueError):
            family.with_quotient("b", (1 + huge)**2 + 1)

    def test_fraction_components_use_python_integer_arithmetic(self):
        # Fraction can retain the integer type supplied by a Rational.
        # Model a small bounded component without a third-party dependency.
        class Byte(int):
            @property
            def numerator(self):
                return self

            def __mul__(self, value):
                return Byte((int(self) * value) % 256)

            __rmul__ = __mul__

        family = recover_counts(Frame("a"), ("", "a"), (Fraction(Byte(1)),))
        self.assertIs(type(family.minimum.weights[0]), int)
        self.assertEqual(family.at_population(256).counts, (256,))
        self.assertEqual(family.with_squared_length("a", Fraction(Byte(2))), family.minimum)

    def test_reject_impossible_or_inexact_observations(self):
        f = Frame("ab")
        half = Fraction(1, 2)
        with self.assertRaises(ValueError):
            recover_counts(f, ("", "a", "ab"), (0, 1), exhaustive=1)
        for roots in ((), (1,), (0, 0, 1), (-1, 1), (half, Fraction(2, 3)), (1, 0),
                      (half, half), (False, 1), (0, True), (0, 0.5), (0, "1")):
            with self.assertRaises(ValueError):
                recover_counts(f, ("", "a", "ab"), roots)
        for stages in (("", "ab"), ("a", "ab"), ("", "b", "a", "ab"), ("", "a", "ac")):
            with self.assertRaises(ValueError):
                recover_counts(f, stages, (0, 1))
        with self.assertRaises(ValueError):
            recover_counts(Frame(()), ("",), ())
        with self.assertRaises(ValueError):
            recover_counts(f, ("", "a", "ab"), (0, 1), exhaustive=1)


if __name__ == "__main__":
    unittest.main()
