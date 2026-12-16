"""CLXXIX. Count small records directly and classify the four-axis case."""
from collections import Counter
from itertools import combinations, product
from math import isqrt
from unittest import TestCase

from sympy import Matrix

from lattice_filtration_equations.quarter_shell import analyse, sample
from lattice_filtration_equations.shell_images import (
    attainable, realize, record_counts, support)


def small_ball(dim, bound):
    if dim == 0:
        yield ()
        return
    r = isqrt(bound)
    for x in range(-r, r+1):
        for tail in small_ball(dim-1, bound-x*x):
            yield (x,)+tail


def twice_inverse(phases):
    # Direct character columns, independently of the binary image rule.
    n = len(phases)
    columns = []
    for j in range(2*n):
        readings = sample(phases, tuple(int(i == j) for i in range(2*n)))
        columns.append(tuple(x for part in zip(*readings) for x in part))
    m = 2*Matrix(columns).T.inv()
    assert all(t.q == 1 for t in m)
    return tuple(tuple(map(int, row)) for row in m.tolist())


def integral_preimage(inverse, z):
    return all(sum(v*x for v, x in zip(row, z)) % 2 == 0 for row in inverse)


def four_axis_census():
    # Quotient row order and independent sign changes of the two channels.
    forms = []
    for row in product(range(4), repeat=4):
        x = tuple((1, 0, -1, 0)[s] for s in row)
        y = tuple((0, 1, 0, -1)[s] for s in row)
        if all(next((t for t in z if t), 0) == 1 for z in (x, y)):
            forms.append((x, y, sum(1 << j for j, t in enumerate(x) if t)))

    def wedge(p, q):
        return tuple(p[i]*q[j]-p[j]*q[i] for i, j in combinations(range(4), 2))

    def det(p, q):
        return p[0]*q[5]-p[1]*q[4]+p[2]*q[3]+p[3]*q[2]-p[4]*q[1]+p[5]*q[0]

    table = {}
    for i, j in combinations(range(len(forms)), 2):
        a, b, c = forms[i]
        u, v, w = forms[j]
        table[i, j] = wedge(a, u), wedge(b, v), c ^ w
    totals = Counter()
    for i, j, k, l in combinations(range(len(forms)), 4):
        a, b, c = table[i, j]
        u, v, w = table[k, l]
        cost = abs(det(a, u)*det(b, v))
        totals[cost, (c ^ w) == 15 if cost == 1 else None] += 1
    return len(forms), totals


class ImageTests(TestCase):
    def test_all_even_supports(self):
        for n in range(2, 11):
            for k in range(2, n+1, 2):
                p = realize(n, k)
                self.assertEqual(support(p), tuple(range(k)))
                self.assertEqual(support(p[::-1]), tuple(range(n-k, n)))
                self.assertEqual(analyse(p).factors, (1,)*n+(2,)*n)
                expected = 8 if n == 2 else 4*(n-k)
                self.assertEqual(record_counts(p, 2).get(2, 0), expected)
                self.assertEqual(record_counts(p, 0), {0: 1})

    def test_all_binary_records(self):
        for k in (2, 4):
            phases = realize(4, k)[::-1]
            inv = twice_inverse(phases)
            for z in product(range(2), repeat=8):
                self.assertEqual(attainable(iter(phases), zip(z[:4], z[4:])),
                                 integral_preimage(inv, z))

    def test_direct_shells(self):
        for n, k, cutoff in ((2, 2, 10), (3, 2, 7), (4, 2, 6), (4, 4, 6), (5, 4, 5)):
            p = realize(n, k)
            inv = twice_inverse(p)
            direct = Counter(sum(x*x for x in z) for z in small_ball(2*n, cutoff)
                             if integral_preimage(inv, z))
            self.assertEqual(record_counts(iter(p), cutoff), direct)

    def test_eight_dimensional_roots(self):
        p = realize(4, 4)
        inv = twice_inverse(p)
        roots = set()
        for z in small_ball(8, 4):
            if not any(z) or not integral_preimage(inv, z):
                continue
            x, y = z[:4], z[4:]
            r = tuple(a+b for a, b in zip(x, y))+tuple(a-b for a, b in zip(x, y))
            roots.add((-r[0],)+r[1:])
        # Doubled E8 roots, constructed independently from their coordinates.
        expected = {v for v in product((-1, 1), repeat=8) if sum(v) % 4 == 0}
        for i, j in combinations(range(8), 2):
            for a, b in product((-2, 2), repeat=2):
                expected.add(tuple(a if h == i else b if h == j else 0 for h in range(8)))
        self.assertEqual(len(expected), 240)
        self.assertEqual(roots, expected)
        self.assertEqual(record_counts(p, 8), {0: 1, 4: 240, 8: 2160})

    def test_four_axis_census(self):
        rows, totals = four_axis_census()
        self.assertEqual(rows, 56)
        self.assertEqual(sum(totals.values()), 367290)
        self.assertEqual(totals[0, None], 226734)
        self.assertEqual(totals[1, False], 72192)
        self.assertEqual(totals[1, True], 12528)

    def test_input_contract(self):
        for n, k in ((1, 2), (4, 1), (6, 0), (6, 7), (6, 4.0), (True, 2)):
            with self.assertRaises(ValueError):
                realize(n, k)
        for p in (((1, 0),), ((0, 0), (1, 1)), ((0, 1, 1), (1, 0, 1), (1, 1, 0))):
            with self.assertRaises(ValueError):
                support(p)
        for bad in ([(0, 1)], [(1, 0), (0, True)]):
            with self.assertRaises(ValueError):
                attainable(realize(2, 2), bad)
        for bound in (False, 1.0, -1, 257):
            with self.assertRaises(ValueError):
                record_counts(realize(2, 2), bound)
