"""Independent checks for proper-subrecord function lattices."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, prod
import unittest

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations.embedding import embed_equation
from lattice_filtration_equations.record_torsion import (
    SAME_GROUP, TREES, addition_records, forest_ranks, least_multiple, proper_equation, quotient, signed_records,
)


def fibers(points, indices):
    groups = defaultdict(list)
    for x in points:
        groups[tuple(x[i] for i in indices)].append(x)
    return list(groups.values())


def profiles(points):
    return [Counter(map(len, fibers(points, indices))) for n in (1, 2, 3)
            for indices in combinations(range(3), n)]


class RecordTorsionTests(unittest.TestCase):
    def test_cells_and_target(self):
        points = list(product(range(2), repeat=3))
        graph = embed_equation(proper_equation(points * 2))
        self.assertEqual(len(graph.rows), 8)
        self.assertEqual(len(graph.columns), 12)
        for (_, x), row in zip(graph.rows, graph.adjacency):
            for (tag, i, pair), bit in zip(graph.columns, row):
                self.assertEqual(tag, "omit")
                self.assertEqual(bit, tuple(x[j] for j in range(3) if j != i) == pair)
        self.assertEqual(quotient(points), (1, ()))
        self.assertIsNone(least_multiple(points, lambda x: prod(x)))
        self.assertEqual(least_multiple(points, lambda x: sum(x)), 1)
        self.assertEqual(quotient(points[:-1]), (0, ()))
        self.assertEqual(quotient(product(range(2), repeat=4)), (1, ()))
        self.assertEqual(quotient(product(range(3), range(4))), (6, ()))

    def test_previous_support_up_to_relabeling(self):
        points = signed_records([(0, 0, 2)])
        old = "000 001 011 012 020 022 101 102 110 111 120 122 200 202 210 212"
        relabeled = {"021"[a] + "012"[b[1] if b[0] == 0 else 2] +
                     "201"[c[1] if c[0] == 0 else 2] for a, b, c in points}
        self.assertEqual(relabeled, set(old.split()))

    def test_signed_congruence(self):
        for m in (2, 3, 4, 5, 6, 9):
            signs = signed_records([('x', 'y', m)])
            self.assertEqual(len(signs), 8*m)
            groups = [g for pair in combinations(range(3), 2) for g in fibers(signs, pair)]
            sums = [sum(signs[x] for x in g) for g in groups]
            self.assertEqual(sorted(s for s in sums if s), [-m, -m, m, m])
            # Connectivity after removing the four distinguished fibers,
            # even for m=2 where their size cannot identify them.
            reached = {next(iter(signs))}
            while True:
                previous = len(reached)
                for g, s in zip(groups, sums):
                    if s == 0:
                        self.assertEqual(len(g), 2)
                        if reached.intersection(g):
                            reached.update(g)
                if len(reached) == previous:
                    break
            self.assertEqual(reached, set(signs))
            self.assertEqual(quotient(signs), (0, (m,)))
            # Independent column Hermite determinant from raw fibers.
            matrix = Matrix([[int(x in g) for g in groups] for x in signs])
            basis = hermite_normal_form(matrix)
            self.assertEqual(basis.det(), m)
            marked = next(iter(signs))
            target = lambda x: 2 * int(x == marked)
            self.assertEqual(least_multiple(signs, target), m // gcd(m, 2))

    def test_addition_chains(self):
        for m in (2, 3, 5, 6, 9, 17, 64):
            points = addition_records(m)
            steps = m.bit_length() + m.bit_count() - 2
            self.assertEqual(len(set(points)), 8 + 24*steps)
            self.assertEqual(quotient(points), (0, (m,)))
            for square in fibers(points, (2,)):
                self.assertEqual(len(square), 4)
                for axis in (0, 1):
                    self.assertEqual(len({x[axis] for x in square}), 2)

    def test_forests(self):
        for trees, factors, ranks in (
            (TREES, ((6, 6, 6), (3, 3, 24)), ((0, 96, 112, 136), (0, 64, 136))),
            (SAME_GROUP, ((2, 2, 84),) * 2,
             ((0, 95, 151, 183, 184), (0, 111, 159, 183, 184))),
        ):
            self.assertEqual(*map(profiles, map(signed_records, trees)))
            for edges, expected, stages in zip(trees, factors, ranks):
                self.assertEqual(quotient(signed_records(edges)), (0, expected))
                self.assertEqual(prod(expected), prod(m for _, _, m in edges))
                self.assertEqual(forest_ranks(edges), stages)
        # Compare the exact squared-volume inequality, including the switch.
        for m in range(2, 60):
            n = 8*m
            proper = n**n < m**(2*(n-1))
            self.assertEqual(forest_ranks([(0, 0, m)]), (0, n-1, n) if proper else (0, n))

    def test_cycle_and_bad_inputs(self):
        parallel = [(0, 0, 2), (0, 0, 4)]
        self.assertEqual(quotient(signed_records(parallel)), (1, (2,)))
        with self.assertRaises(ValueError):
            forest_ranks(parallel)
        for bad in ([], [(1,)], [(1, 2), (3, 4, 5)]):
            with self.assertRaises(ValueError):
                proper_equation(bad)
        with self.assertRaises(ValueError):
            least_multiple([(1, 2)], lambda _: "1")
        for bad in (1, 2.5):
            with self.assertRaises(ValueError):
                addition_records(bad)
            for build in (signed_records, forest_ranks):
                with self.assertRaises(ValueError):
                    build([(0, 0, bad)])
