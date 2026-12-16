"""CLXXVI. Finite minimality check independent of the port lattice algorithm."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import gcd
from unittest import TestCase

from sympy import Matrix, eye

from lattice_filtration_equations.boundary_theta import unit_pair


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
