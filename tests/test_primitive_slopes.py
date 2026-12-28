"""CCXXIII. No slope filtering in the reference census or tree oracle."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt
import unittest

from lattice_filtration_equations.observation_decisions import optimal
from lattice_filtration_equations.primitive_slopes import BlockMenu, least_row, slope_windows
from lattice_filtration_equations.tied_roots import pair


def census(limit, period, width, lower):
    """Count all edges by visiting multiples, group every admissible endpoint."""
    inc = [0]*(limit+1)
    for d in range(2, limit+1):
        for i in range(d, limit+1, d):
            inc[i] += 1
    groups = defaultdict(list)
    e = 0
    for n, delta in enumerate(inc):
        e += delta
        k, r = divmod(n, period)
        if k and r < width and n-r >= lower:
            groups[Q(e, k)].append(n)
    return {q: xs for q, xs in groups.items() if len(xs) > 1}


def edge_sum(n):
    """Independent check by constant quotient intervals."""
    d, e = 2, 0
    while d <= n:
        q = n//d
        last = n//q
        e += q*(last+1-d)
        d = last+1
    return e


class PrimitiveTests(unittest.TestCase):
    def test_shortness_prefix(self):
        self.assertEqual(census(22500, 90, 5, 90), {})
        groups = census(8342, 6, 3, 12)
        pairs = sorted((x, y) for xs in groups.values() for x, y in combinations(xs, 2)
                       if x < 5560)
        self.assertEqual(pairs, [(38, 42), (332, 336), (506, 517), (920, 930)])
        for x, y in pairs:
            k, l = x//6, y//6
            self.assertLessEqual(3*(l-k)**2, 2*l)
            for j in range(3, x+1, 2):
                self.assertEqual(pair(j, x) == pair(j, y), 3*gcd(k, l) % j == 0)

    def test_progressions(self):
        for p, w, limit, cap in ((6, 3, 51400, 5), (9, 7, 15261, 2),
                                 (30, 3, 13980, 1), (90, 5, 22500, 2),
                                 (630, 3, 11341, 1)):
            windows = list(slope_windows(p, w, limit, cap))
            self.assertEqual(len(windows), len(dict(windows)))
            got = {}
            for q, indices in windows:
                self.assertGreaterEqual(len(indices), 2)
                self.assertEqual(indices.step, q.denominator)
                self.assertEqual(indices[0] % q.denominator, 0)
                hits = [n for k in indices for n in range(p*k, min(p*k+w, limit+1))
                        if edge_sum(n) == q*k]
                if len(hits) > 1:
                    got[q] = hits
            expected = census(limit, p, w, 10000)
            self.assertEqual(got, {q: xs for q, xs in expected.items() if q.denominator <= cap})
        self.assertEqual(census(13979, 30, 3, 10000), {})

    def test_controls(self):
        for period, width, x, y, slope in (
                (30, 3, 13951, 13980, 261), (30, 3, 462992, 463020, 366),
                (18, 3, 174097, 174151, 202), (70, 5, 2197164, 2197233, 963),
                (126, 7, 9509225, 9509347, 1918), (42, 3, 502971673, 502971799, 806),
                (6, 3, 174097, 174151, Q(202, 3)), (6, 3, 13951, 13980, Q(261, 5)),
                (6, 3, 385922344802, 385922345604, 155)):
            k, l = x//period, y//period
            g = gcd(k, l)
            a, b = k//g, (l-k)//g
            self.assertEqual(gcd(a, b), 1)
            windows = dict(slope_windows(period, width, y, slope.denominator))
            u, v = edge_sum(x), edge_sum(y)
            for n, e in ((x, u), (y, v)):
                self.assertIn(n//period, windows[slope])
                self.assertLess(n % period, width)
                self.assertEqual(e, slope*(n//period))
                self.assertEqual((e+n-isqrt(n)) % 2, 0)
            self.assertEqual(u % a, 0)
            self.assertEqual(v-u, b*(u//a))
            self.assertEqual(g//gcd(g, u//a), slope.denominator)

    def test_one_block_plans_and_split(self):
        xs = range(4)
        subsets = [s for n in range(5) for s in combinations(xs, n)]
        prices = {0: Q(3, 2), 1: 1}
        for a, b in product(subsets, repeat=2):
            menu = BlockMenu(xs, {0: a, 1: b})
            tests = {i: lambda x, s=s: (None if x in s else x,)
                     for i, s in enumerate((a, b))}
            self.assertEqual(menu.remaining(tests).sources, set(a) & set(b))
            for target in (int, lambda x: x % 2, lambda x: -3):
                parts = menu.split(target)
                for goal in ("mean", "worst"):
                    ref = optimal(xs, tests, target, costs=prices, objective=goal)
                    plan = menu.plan(target, costs=prices, objective=goal)
                    self.assertEqual(ref is None, plan is None)
                    self.assertEqual(ref is None, parts is None)
                    if plan is not None:
                        self.assertEqual(plan[0], ref.cost)
                        left = menu.remaining(plan[1]).sources
                        self.assertLessEqual(len({target(x) for x in left}), 1)
                if parts is not None:
                    for x in xs:
                        self.assertEqual(parts[0][x]+parts[1][x], target(x))
                    for i, s in enumerate((a, b)):
                        self.assertLessEqual(len({parts[i][x] for x in s}), 1)

    def test_sieve_menu(self):
        xs = (385922344802, 385922344831, 385922345292, 385922345604)
        menu = BlockMenu.sieve(xs, (5, 11))
        self.assertEqual(menu.plan(costs={5: 5, 11: 11}, objective="mean"),
                         (Q(21, 2), (5, 11)))
        self.assertEqual(menu.plan(), (Q(2), (5, 11)))
        self.assertEqual(least_row(xs), 7)
        self.assertEqual(least_row(xs, ties_only=True), 75)
        for i in (0, 1):
            self.assertEqual(menu.plan(lambda x: int(x == xs[2*i]))[0], 1)
        self.assertIsNone(BlockMenu.sieve(xs, (5, 15)).plan())
        for xs in ((38, 42), (174097, 174151), (51272, 51290, 51296)):
            for ties in (True, False):
                for j in range(5, min(xs)+1, 2):
                    answers = {pair(j, x) for x in xs}
                    if len(answers) == len(xs) and (not ties or all(u == v for u,v in answers)):
                        self.assertEqual(least_row(xs, ties_only=ties), j)
                        break
                else:
                    self.fail("No separator")

    def test_invalid(self):
        for args in ((1,1,10000,1), (6,7,10000,1), (8,8,10000,1), (6,3,9999,1),
                     (6,3,10**12+1,1), (6,3,10000,False), (6,3,10000,0)):
            with self.assertRaises(ValueError):
                list(slope_windows(*args))
        for xs in ((), (38,), (38,38), (38,41), (38,42.)):
            with self.assertRaises(ValueError):
                least_row(xs)
        for rows in ((2,), (5,5), (41,), (6,), (5.,)):
            with self.assertRaises(ValueError):
                BlockMenu.sieve((38,42), rows)
        with self.assertRaises(ValueError):
            BlockMenu([1,2], {0: [3]})
        menu = BlockMenu([1,2], {0: [1]})
        for costs in ({0: 0}, {0: 1.0}, {1: 1}):
            with self.assertRaises(ValueError):
                menu.plan(costs=costs)
        with self.assertRaises(ValueError):
            menu.split(float)
