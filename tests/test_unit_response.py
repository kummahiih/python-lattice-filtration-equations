"""CLXXVI. Finite minimality check independent of the port lattice algorithm."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from unittest import TestCase

from sympy import Matrix, eye

from lattice_filtration_equations.boundary_theta import unit_pair
from lattice_filtration_equations.theta_cosets import coset_shell_counts


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([row[:j] + row[j+1:] for row in a[1:]])
               for j, x in enumerate(a[0]) if x)


def period(a, left, determinant):
    # Cramer's rule on a unit drop. The least clearing factor is the
    # determinant divided by its gcd with all replaced determinants.
    g = determinant
    for j in range(len(a)):
        g = gcd(g, det([row[:j] + [v] + row[j+1:] for row, v in zip(a, left)]))
    return determinant // g


def signature(a, columns):
    # C'C includes both terminal degrees less the shared direct edge.
    # Record the successive matrix moments C' A^j C as integers.
    z = columns
    result = []
    for _ in range(2*len(a)):
        result.extend(sum(x*y for x, y in zip(u, v)) for u in columns for v in z)
        z = [[sum(x*y for x, y in zip(row, v)) for row in a] for v in z]
    return tuple(result)


def survey(h):
    """Include the direct edge in both graphs. Order vertices by attachment."""
    pairs = list(combinations(range(h), 2))
    classes = {}
    count = 0
    for labels in combinations_with_replacement(range(4), h):
        columns = [[(label >> j) & 1 for label in labels] for j in (0, 1)]
        for mask in range(1 << len(pairs)):
            a = [[0]*h for _ in range(h)]
            for i, (x, y) in enumerate(zip(*columns)):
                a[i][i] = x+y
            for bit, (i, j) in enumerate(pairs):
                if mask >> bit & 1:
                    a[i][i] += 1
                    a[j][j] += 1
                    a[i][j] = a[j][i] = -1
            d = det(a)
            if d:
                count += 1
                key = signature(a, columns)
                classes.setdefault(key, set()).add(period(a, columns[0], d))
    return count, len(classes), max(map(len, classes.values()))


class UnitResponseTests(TestCase):
    def test_exhaustion_below_seven(self):
        self.assertEqual([survey(h) for h in range(1, 5)],
                         [(3, 3, 1), (15, 12, 1), (128, 68, 1), (1922, 573, 1)])

    def test_reflection_and_period_change(self):
        first, second = unit_pair()
        l, r = Matrix(first.laplacian), Matrix(second.laplacian)
        for lap in (l, r):
            self.assertTrue(all(lap[i, j] in (0, -1) for i, j in combinations(range(7), 2)))
        v = Matrix([0, 0, 0, 1, -1, 1, -1])
        q = eye(7) - v*v.T/2
        self.assertEqual(q.T*q, eye(7))
        self.assertEqual(q*l*q.T, r)
        for p, m in ((first, 15), (second, 30)):
            a = [list(row[2:]) for row in p.laplacian[2:]]
            self.assertEqual(det(a), 180)
            self.assertEqual(period(a, [1, 1, 1, 0, 0], 180), m)
            self.assertEqual(p.index, m)
            self.assertEqual(p.response[0][0], F(13, 15))
            self.assertEqual(p.interior_factors, (3, 60))
        self.assertEqual(first.lift((15, 0)), (15, 0, 10, 11, 11, 8, 5))
        with self.assertRaises(ValueError):
            second.lift((15, 0))
        self.assertEqual(second.lift((30, 0)), (30, 0, 20, 19, 25, 13, 13))

    def test_first_different_harmonic_norm(self):
        first, second = unit_pair()
        # A squared norm at most 143 forces every coordinate into [-11,11].
        for net, expected in ((first, 2), (second, 0)):
            ref = Counter()
            generator = net.lift((net.index, 0))
            for a, b in product(range(-11, 12), repeat=2):
                m, rem = divmod(a-b, net.index)
                if rem == 0:
                    q = sum((m*v+b)**2 for v in generator)
                    if q <= 143:
                        ref[q] += 1
            actual = coset_shell_counts(net.harmonic_map().source, (0, 0), 143)
            self.assertEqual(actual, dict(ref))
            self.assertEqual(ref[143], expected)
            self.assertEqual({q: n for q, n in ref.items() if q < 143},
                             {0: 1, 7: 2, 28: 2, 63: 2, 112: 2})

    def test_first_different_grounded_energy(self):
        vertices = set(range(7))
        free = sorted(vertices - {1})
        first, second = unit_pair()
        for net, expected in ((first, {(1,), (6,), (1, 6)}), (second, {(1,), (4,)})):
            edges = [(i, j) for i, j in combinations(range(7), 2) if net.laplacian[i][j]]
            small = set()
            for size in range(1, 7):
                for side in combinations(free, size):
                    cut = sum((i in side) != (j in side) for i, j in edges)
                    self.assertGreaterEqual(cut, 2)
                    if cut == 2:
                        small.add(side if size <= 3 else tuple(sorted(vertices.difference(side))))
            self.assertEqual(small, expected)
            # With vertex 1 grounded, the sum of absolute edge differences
            # bounds each coordinate and is at most the integer energy.
            counts = Counter()
            for values in product(range(-2, 3), repeat=6):
                x = (values[0], 0) + values[1:]
                q = sum((x[i]-x[j])**2 for i, j in edges)
                if q <= 2:
                    counts[q] += 1
            self.assertEqual(counts, {0: 1, 2: 2*len(expected)})
