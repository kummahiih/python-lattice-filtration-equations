"""CCXXII. Independent edge increments, quotient intervals and all pairs."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import isqrt, lcm
import unittest

from lattice_filtration_equations.short_separators import (
    grid_blocks, grid_collisions, interval_rows, short_row,
)
from lattice_filtration_equations.tied_roots import pair


def reference(n):
    # Constant-quotient intervals, independent of both hyperbola routines.
    d, count = 2, 0
    while d <= n:
        q = n//d
        last = n//q
        count += (last-d+1)*q
        d = last+1
    return count


class ShortTests(unittest.TestCase):
    def test_grid_against_unfiltered_blocks(self):
        for period, width, limit in ((6, 3, 1040), (10, 5, 349), (18, 9, 416),
                                     (30, 3, 13980), (90, 5, 9163), (630, 3, 7250),
                                     (11, 11, 546), (4, 1, 287), (5, 1, 4)):
            steps = [0]*(limit+1)
            for d in range(2, limit+1):
                for i in range(d, limit+1, d):
                    steps[i] += 1
            buckets = defaultdict(list)
            e = 0
            for n, jump in enumerate(steps):
                e += jump
                self.assertEqual((e+n-isqrt(n)) % 2, 0)
                k, r = divmod(n, period)
                if k and r < width:
                    buckets[Fraction(e, k)].append(n)
            expected = {q: tuple(combinations(xs, 2)) for q, xs in buckets.items()
                        if len(xs) > 1}
            self.assertEqual(grid_collisions(period, width, limit), expected)
            self.assertEqual(grid_collisions(period, width, limit, max_denominator=1),
                             {q: pairs for q, pairs in expected.items() if q.denominator == 1})
        self.assertEqual(grid_collisions(6, 3, 517)[Fraction(65, 2)], ((506, 517),))
        self.assertNotIn(Fraction(65, 2), grid_collisions(6, 3, 516))

    def test_known_pairs_and_local_edge_sums(self):
        for a,b,x,y,p in ((3,5,13951,13980,261), (3,5,462992,463020,366),
                          (3,9,174097,174151,202), (5,7,2197164,2197233,963),
                          (7,9,9509225,9509347,1918), (3,7,502971673,502971799,806)):
            period = 2*lcm(a,b)
            for n in (x,y):
                k, r = divmod(n, period)
                self.assertLess(r, a)
                self.assertEqual(reference(n), p*k)
                for j in (a,b):
                    root = Fraction(n//j, 4*p*k)
                    self.assertEqual(pair(j, n), (root, root))
                    self.assertEqual(pair(j, x), pair(j, y))
            # Directly count paired divisors of each *new* integer.
            gain = sum(2*sum(n%d == 0 for d in range(1, isqrt(n)+1))
                       - (isqrt(n)**2 == n) - 1 for n in range(x+1,y+1))
            self.assertEqual(gain, p*(y//period - x//period))
        self.assertIn((Fraction(202), 9675), grid_blocks(18, 3, 174151, max_denominator=1))

    def test_rows(self):
        for xs in ((38, 42), (332, 336), (506, 517), (920, 930),
                   (51272, 51290, 51296), (174097, 174151)):
            x, y = xs[0], xs[-1]
            free, fixed = interval_rows(reversed(xs))
            self.assertGreaterEqual(free, y-x)
            self.assertEqual(fixed, next(j for j in range(5, x+1, 2)
                                         if x//j == y//j and x//j % 2 == 0))
            for j in (free, fixed, short_row(x)):
                self.assertTrue(5 <= j <= x and j % 2)
                self.assertEqual(len({pair(j, n) for n in xs}), len(xs))
            self.assertEqual({n//short_row(x) for n in xs}, {2*max(1, isqrt(x)//16)})
        for s in (*range(32, 500), 10**30):
            for x in (s*s+(-s*s)%6, ((s+1)**2-1)//6*6):
                if isqrt(x) != s:
                    continue
                j = short_row(x)
                self.assertTrue(5*s <= j <= 18*s and j%2)
                self.assertEqual((x+5*s)//j, x//j)
                self.assertEqual(x//j, 2*(s//16))

    def test_bounds_and_format(self):
        for args in ((1,1,1), (6,7,10), (6,1,0), (True,1,7), (90,5,1.5)):
            with self.assertRaises(ValueError):
                list(grid_blocks(*args))
        for cap in (0, 1.0, False):
            with self.assertRaises(ValueError):
                list(grid_blocks(90, 5, 10, max_denominator=cap))
        for xs in ((), (38,), (38,38), (8,13), (38,43), (38,42.0)):
            with self.assertRaises(ValueError):
                interval_rows(xs)
        for x in (8, 9, 15, 42.0):
            with self.assertRaises(ValueError):
                short_row(x)
