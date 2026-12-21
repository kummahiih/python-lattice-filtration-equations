"""Check bounded recovery against direct rounding of disjoint counts."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import unittest

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.filter_arrows import sieve_network
from lattice_filtration_equations.population_counts import PopulationCounts
from lattice_filtration_equations.rounded_roots import recover_rounded


class RoundedRootTests(unittest.TestCase):
    def test_all_three_label_chains_and_displays_on_thirds(self):
        f = Frame("cab")
        grid = tuple(Fraction(i, 3) for i in range(4))
        observed = defaultdict(list)
        chains = set()
        for m in range(1, 10):
            # Compare distances to every grid point. A tie takes the larger.
            display = [min(grid, key=lambda x: (abs(x - Fraction(h, m)), -x))
                       for h in range(m + 1)]
            for counts in product(range(m + 1), repeat=3):
                if sum(counts) > m:
                    continue
                levels = sorted(set(counts))
                by_label = dict(zip(f.labels, counts))
                stages = ("",) + tuple("".join(v for v in f.labels if by_label[v] <= t)
                                      for t in levels)
                chains.add(stages)
                readings = tuple(display[h] for h in counts)
                weights = tuple(b - a for a, b in zip([0] + levels, levels))
                observed[stages, readings].append(PopulationCounts(m, counts, weights))
        self.assertEqual(len(chains), 13)
        self.assertEqual(sum(map(len, observed.values())), 714)

        for stages, readings in product(chains, product(grid, repeat=3)):
            expected = sorted(observed[stages, readings],
                              key=lambda s: (s.population, sorted(set(s.counts))))
            full = [s for s in expected if sum(s.counts) == s.population]
            for exhaustive, solutions in ((False, expected), (True, full)):
                actual = recover_rounded(f, stages, readings, max_population=9,
                                         scale=3, exhaustive=exhaustive)
                self.assertEqual(list(actual), solutions, (stages, readings, exhaustive))

    def test_rounded_sieve_and_known_quotient(self):
        sieve = sieve_network(12, [3])
        roots = (Fraction(4, 100),) * 2
        args = sieve.frame, sieve.prefixes, roots
        small = [PopulationCounts(m, (1, 1), (1,)) for m in range(23, 29)]
        large = [PopulationCounts(m, (2, 2), (2,)) for m in range(45, 51)]
        self.assertEqual(list(recover_rounded(*args, max_population=50)), small + large)
        q = sieve.equations.stages["L1"].quotient_det_squared
        self.assertEqual(q, 9)
        anchored = list(recover_rounded(*args, max_population=50, quotient=((3, "D"), q)))
        self.assertEqual(anchored, large)
        self.assertIn(PopulationCounts(sieve.mass, (2, 2), (2,)), anchored)

    def test_half_up_edges_and_clipping(self):
        def counts(display):
            rows = recover_rounded(Frame("a"), ("", "a"), (display,), max_population=200)
            return [row.counts[0] for row in rows if row.population == 200]

        self.assertEqual(counts(0), [0])
        self.assertEqual(counts(Fraction(1, 100)), [1, 2])
        self.assertEqual(counts(Fraction(99, 100)), [197, 198])
        self.assertEqual(counts(1), [199, 200])

    def test_equal_display_with_distinct_blocks(self):
        f = Frame("ba")

        def pairs(quotient=None):
            rows = recover_rounded(f, reversed(("", "a", "ab")), iter((0, 0)),
                                   scale=1, max_population=7, quotient=quotient)
            return [row.counts for row in rows if row.population == 7]

        self.assertEqual(pairs(), [(1, 0), (2, 0), (3, 0), (2, 1), (3, 1), (3, 2)])
        self.assertEqual(pairs(("a", 1)), [(1, 0), (2, 0), (3, 0)])
        self.assertEqual(pairs(("b", 3)), [(2, 0), (2, 1)])
        self.assertEqual(pairs(("b", 1)), [])

    def test_exhaustive_rounding_can_move_the_sum_either_way(self):
        for scale, root in ((2, Fraction(1, 2)), (10, Fraction(3, 10))):
            rows = recover_rounded(Frame("abc"), ("", "abc"), (root,) * 3,
                                   max_population=9, scale=scale, exhaustive=True)
            self.assertEqual(list(rows), [PopulationCounts(3*i, (i,) * 3, (i,))
                                          for i in range(1, 4)])

    def test_exact_grid_beyond_float_precision(self):
        scale = 10**80
        for tick, counts in ((scale // 3, [(1,)]), (scale // 3 + 1, [])):
            rows = recover_rounded(Frame("a"), ("", "a"), (Fraction(tick, scale),),
                                   max_population=3, scale=scale)
            self.assertEqual([row.counts for row in rows], counts)

    def test_invalid_inputs(self):
        def run(readings=(0, 0), stages=("", "ab"), max_population=4, **options):
            return list(recover_rounded(Frame("ab"), stages, readings,
                                        max_population=max_population, **options))

        for readings in ((), (0,), (0, 0, 0), (False, 0), (0, 0.0), (-1, 0),
                         (2, 0), ("0", 0), (Fraction(1, 3), 0)):
            with self.assertRaises(ValueError):
                run(readings)
        for stages in (("", "a"), ("a", "ab"), ("", "a", "b", "ab")):
            with self.assertRaises(ValueError):
                run(stages=stages)
        with self.assertRaises(ValueError):
            list(recover_rounded(Frame(()), ("",), (), max_population=2))
        for value in (0, -1, True, 1.0, Fraction(1)):
            with self.assertRaises(ValueError):
                run(scale=value)
            with self.assertRaises(ValueError):
                run(max_population=value)
        with self.assertRaises(ValueError):
            run(exhaustive=1)
        for pair in ((), ("a",), ("a", 1, 1), ("x", 1), ("a", True), ("a", 0),
                     ("b", 9.0), ("b", Fraction(3, 2)), ("b", 8)):
            with self.assertRaises(ValueError):
                run(quotient=pair)


if __name__ == "__main__":
    unittest.main()
