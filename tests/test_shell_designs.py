"""CLXXXII. Check every seed and the unbounded induction separately."""
from collections import Counter
from itertools import combinations
from unittest import TestCase

from sympy import Matrix

from lattice_filtration_equations.quarter_shell import channels
from lattice_filtration_equations.shell_correction import pair_excess
from lattice_filtration_equations.shell_designs import (
    family_certificate, four_axis_profiles, shortest)


class DesignTests(TestCase):
    def test_seed_minors(self):
        for n in range(4, 9):
            p = shortest(n)
            a, b = channels(p)
            costs = pair_excess(p)
            for i, j in combinations(range(n+2), 2):
                kept = [k for k in range(n+2) if k not in (i, j)]
                determinants = [abs(op.extract(kept, range(n)).det()) for op in (a, b)]
                self.assertNotIn(0, determinants)
                self.assertEqual(costs[i, j], determinants[0]*determinants[1])

    def test_affine_labels(self):
        for seed in range(8, 11):
            for channel in (False, True):
                old, p, q = family_certificate(seed, channel)
                self.assertEqual(len(old), seed)
                self.assertEqual((len(p), len(q)), (3, 3))
                for triple in p, q:
                    self.assertTrue(all(sum(row) == 0 for row in zip(*triple)))
                for count in (1, 2, 3, 9):
                    n = seed-2+3*count
                    op = channels(shortest(n))[int(channel)]
                    added = tuple((x+t*u, y+t*v) for t in range(count)
                                  for (x, y), (u, v) in zip(p, q))
                    h = Matrix(old+added).T
                    self.assertEqual(h*op, Matrix.zeros(2, n))
                    self.assertNotEqual(op[:n, :].det(method="domain-ge"), 0)
                    self.assertTrue(all(x*v != y*u for (x, y), (u, v)
                                        in combinations(old+added, 2)))

    def test_pair_deletions(self):
        for n in range(1, 13):
            rows = shortest(n)
            self.assertEqual(len(rows), max(6, n+2))
            costs = pair_excess(rows)
            self.assertNotIn(None, costs.values())
            self.assertEqual(len(costs), len(rows)*(len(rows)-1)//2)
            if n >= 4:
                for p in (2, 3, 5, 7, 11):
                    if p <= n:
                        self.assertTrue(any(c % p == 0 for c in costs.values()))

    def test_profiles(self):
        shapes, profiles = four_axis_profiles()
        best = (1,)*6+(3,)*6+(4,)*3
        other = (1,)*6+(3,)*4+(4,)*3+(5,)*2
        self.assertEqual(shapes, 21)
        self.assertEqual(profiles, {best: 491520, other: 368640})
        self.assertEqual(Counter(pair_excess(shortest(4)).values()), Counter(best))

    def test_input_contract(self):
        for bad in (0, -2, True, 6.0):
            with self.assertRaises(ValueError):
                shortest(bad)
        for args in ((5, False), (10, 0), (12, True), (8.0, False)):
            with self.assertRaises(ValueError):
                family_certificate(*args)
        for seed in (6, 7):
            self.assertEqual(family_certificate(seed, False)[1:], ((), ()))
