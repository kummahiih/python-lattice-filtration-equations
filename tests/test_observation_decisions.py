"""CCXXII. Independent edge masses, menu lower bound and decision costs."""
from fractions import Fraction as Q
from itertools import combinations, product
import unittest

from lattice_filtration_equations.cutoff_recovery import collisions
from lattice_filtration_equations.observation_decisions import (
    Answer, least_second, optimal, quantized, row_three_fibers,
)
from lattice_filtration_equations.tied_roots import pair, recover


def brute(states, options, costs, target, mean=False):
    """Enumerate unused tests, allowing even constant tests and useless branches."""
    if len({target(x) for x in states}) == 1:
        return Q(0)
    scores = []
    for i, test in options.items():
        rest = {j: t for j, t in options.items() if i != j}
        values = []
        for a in set().union(*(test(x) for x in states)):
            child = [x for x in states if a in test(x)]
            score = brute(child, rest, costs, target, mean)
            if score is None:
                break
            values.append(score * len(child) / len(states) if mean else score)
        else:
            scores.append(costs[i] + (sum(values) if mean else max(values)))
    return min(scores, default=None)


def replay(tree, x, tests, costs, target):
    """All compatible transcripts for x must give the same answer."""
    if isinstance(tree, Answer):
        if tree.value != target(x):
            raise AssertionError("Wrong target")
        return Q(0)
    return costs[tree.test] + max(replay(tree.branches[a], x, tests, costs, target)
                                  for a in tests[tree.test](x))


class DecisionTests(unittest.TestCase):
    def test_all_binary_supports_on_three_states(self):
        states = range(3)
        costs = {0: Q(2, 3), 1: 1}
        tables = tuple(product(((0,), (1,), (0, 1)), repeat=3))
        for t, u in product(tables, repeat=2):
            tests = {0: t.__getitem__, 1: u.__getitem__}
            for target in (int, lambda x: x % 2):
                result = optimal(states, tests, target, costs=costs)
                ref = brute(states, tests, costs, target)
                if ref is None:
                    self.assertIsNone(result)
                else:
                    self.assertEqual(result.cost, ref)
                    self.assertEqual(max(replay(result, x, tests, costs, target)
                                         for x in states), ref)

    def test_mean_and_adaptation(self):
        states = [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1)]
        tests = {i: lambda x, i=i: (x[i],) for i in range(3)}
        for costs in ({0: 1, 1: 1, 2: 1}, {0: 3, 1: 1, 2: Q(5, 2)}):
            for target in (tuple, lambda x: x[1] + x[2]):
                result = optimal(states, tests, target, costs=costs, objective="mean")
                ref = brute(states, tests, costs, target, mean=True)
                self.assertEqual(result.cost, ref)
                self.assertEqual(sum(replay(result, x, tests, costs, target)
                                     for x in states) / len(states), ref)
        tree = optimal(states, tests)
        self.assertEqual((tree.test, tree.cost), (0, 2))
        self.assertEqual([tree.branches[i].test for i in (0, 1)], [1, 2])
        self.assertIsNone(optimal(states, {}))
        self.assertEqual(optimal(states, {}, lambda x: 7), Answer(7))

    def test_uncertain_rounding(self):
        triple = [51272, 51290, 51296]
        grid = 2**19
        self.assertEqual([quantized(5, x, grid) for x in triple],
                         [((2621, 2621),), ((2622, 2622),), ((2622, 2621),)])
        self.assertEqual(quantized(5, triple[0], 2*grid), quantized(5, triple[1], 2*grid))
        for radius, possible in ((0, True), (Q(38, 2137), True), (Q(1, 50), False)):
            tests = {p: lambda x, p=p: quantized(15, x, grid, p, radius)
                     for p in (0, Q(1, 2))}
            for x in triple:
                for p, test in tests.items():
                    # Check interval intersection with each half-open tick cell.
                    expected = []
                    for root in pair(15, x):
                        z = grid*root+p
                        expected.append([k for k in range(871, 877)
                                         if z+radius >= k and z-radius < k+1])
                    self.assertEqual(test(x), tuple(product(*expected)))
            tree = optimal(triple, tests)
            if possible:
                self.assertEqual(tree.cost, 2)
                for x in triple:
                    replay(tree, x, tests, {0: 1, Q(1, 2): 1}, int)
            else:
                self.assertIsNone(tree)

    def test_domain(self):
        for bad in (7, True, 9.0):
            with self.assertRaises(ValueError):
                row_three_fibers(bad)
        for xs in ((), (6, 7), (38, 38), (38, 41)):
            with self.assertRaises(ValueError):
                least_second(xs)
        for scale, phase, radius in ((0, 0, 0), (2, 0.1, 0), (2, 1, 0), (2, 0, -1)):
            with self.assertRaises(ValueError):
                quantized(3, 12, scale, phase, radius)
        for args in ({"costs": {}}, {"costs": {0: 0}}, {"costs": {0: 0.1}},
                     {"objective": "bad"}, {"objective": "mean"}):
            with self.assertRaises(ValueError):
                optimal([1, 2], {0: lambda x: (0, 1)}, **args)
        for states, test in (([], (1,)), ([1, 1], (1,)), ([1, 2], ())):
            with self.assertRaises(ValueError):
                optimal(states, {0: lambda x: test})


class SecondRowsTests(unittest.TestCase):
    def test_full_fibers(self):
        xs = row_three_fibers(1_000_000)
        self.assertEqual([f[0] for f in xs],
                         [38, 332, 506, 920, 5863, 13951, 15950, 51272, 137282, 174097,
                          194587, 462992, 909386])
        self.assertEqual([f for f in xs if len(f) != 2], [(51272, 51290, 51296)])
        self.assertEqual([least_second(f) for f in xs], [5]*5 + [7] + [5]*5 + [7, 5])
        self.assertEqual([least_second(f, True) for f in xs],
                         [9, 11, 21, 5, 19, 11, 5, 29, 15, 13, 7, 11, 9])
        self.assertEqual(row_three_fibers(38), [(38, 42)])
        self.assertEqual(collisions(60_000)[3], {p for f in xs for p in combinations(f, 2)
                                                 if p[1] <= 60_000})
        # Every listed reading also has the asserted *complete* inverse.
        masses = {x: 2*sum(x//d for d in range(2, x+1)) for f in xs for x in f}

        def roots(x, j):
            return Q((x//j+1)//2, masses[x]), Q(x//j//2, masses[x])

        def works(f, j, tied=True):
            if j > f[0]:
                return False
            readings = {roots(x, j) for x in f}
            return len(readings) == len(f) and (not tied or all(a == b for a, b in readings))

        for f in xs:
            q = roots(f[0], 3)[0]
            self.assertEqual(tuple(recover(3, q)), f)
            self.assertEqual({roots(x, 3) for x in f}, {(q, q)})
            for tied in (False, True):
                winner = least_second(f, tied)
                self.assertTrue(works(f, winner, tied))
                self.assertFalse(any(works(f, j, tied) for j in range(5, winner, 2)))
            self.assertTrue(works(f, 7, False))
            self.assertTrue(any(works(f, j) for j in (17, 31, 71)))
        for j in range(5, xs[0][0]//2+1, 2):
            if works(xs[0], j):
                rest = [f for f in xs if not works(f, j)]
                self.assertTrue(rest)
                self.assertFalse(any(all(works(f, k) for f in rest)
                                     for k in range(5, rest[0][0]//2+1, 2)))
        for f in xs:
            for x, y in combinations(f, 2):
                for j in range(5, 316, 2):
                    if 4*j*j <= x:
                        self.assertEqual(roots(x, j) == roots(y, j),
                                         (3*(x//6)) % j == (3*(y//6)) % j == 0)

    def test_one_menu_two_different_failures(self):
        # A separate quotient-interval sum checks the four large witnesses.
        def interval_sum(x):
            d, total = 2, 0
            while d <= x:
                quotient = x//d
                last = x//quotient
                total += (last-d+1)*quotient
                d = last+1
            return total

        xs = (385922344802, 385922344831, 385922345292, 385922345604)
        masses = [2*interval_sum(x) for x in xs]

        def roots(j, i):
            m = xs[i]//j
            return Q((m+1)//2, masses[i]), Q(m//2, masses[i])

        def missed(j):
            return [(a, b) for a, b in combinations(range(4), 2)
                    if roots(j, a) == roots(j, b)]

        self.assertEqual({roots(3, i) for i in range(4)}, {(Q(1, 310),)*2})
        self.assertEqual(missed(5), [(0, 1)])
        self.assertEqual(missed(11), [(1, 2)])
        self.assertEqual(missed(55), [])
        self.assertEqual(missed(7), [])
        self.assertEqual(next(j for j in range(5, 76, 2) if not missed(j)
                              and all(x//j % 2 == 0 for x in xs)), 75)
