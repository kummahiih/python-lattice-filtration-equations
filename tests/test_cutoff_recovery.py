"""CCXXI. Independent graph counts, diagonal flags and exhaustive decisions."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
import unittest

from lattice_filtration_equations import canonical_filtration
from lattice_filtration_equations.cutoff_recovery import (
    ROWS, PairEquation, collisions, fibers, joint_ties, profile, record, root_tests,
    row_three_followup, two_step, unresolved,
)
from lattice_filtration_equations.probability_root import root_filter
from lattice_filtration_equations.tied_roots import pair, recover


def direct_edges(x):
    return sum(x // d - 1 for d in range(1, x + 1))


def diagonal_flag(diagonal):
    gram = [[d if i == j else 0 for j in range(len(diagonal))]
            for i, d in enumerate(diagonal)]
    return canonical_filtration(gram)


def entries(stages):
    return tuple(next(j for j, stage in enumerate(stages)
                      if any(v[i] for v in stage.basis))
                 for i in range(stages[-1].rank))


class RecoveryTests(unittest.TestCase):
    def test_graph_and_flags(self):
        # Visit every edge once, on insertion of the larger endpoint.
        mass = 0
        counts = {n: [0, 0] for n in ROWS}
        for x in range(1, 4096):
            for d in range(1, x):
                if x % d == 0:
                    mass += 2
                    if d in counts:
                        counts[d][int(x % 2 == 0)] += 1
            if x in counts:
                counts[x][0] += 1  # hub 1 -> x
            if x < 9:
                continue
            roots = tuple((Q(r, mass), Q(d, mass)) for r, d in counts.values())
            diagonal = tuple(c + 1 for row in counts.values() for c in row)
            stages = diagonal_flag(diagonal)
            rec = record(x)
            self.assertEqual(rec.roots, roots)
            self.assertEqual(rec.diagonal, diagonal)
            self.assertEqual(rec.entry, entries(stages))
            self.assertEqual(rec.bits, tuple(r - d for r, d in counts.values()))
            if x in (9, 10, 38, 42, 58, 121):
                flag = root_filter(x, ROWS)
                self.assertEqual(stages, flag.stages)
                self.assertEqual(rec.bits, tuple(flag.bit(n) for n in ROWS))

    def test_every_subset(self):
        xs = range(9, 4096)
        table = {x: record(x) for x in xs}
        expected = ({1: 4079, 2: 4}, {1: 4067, 2: 10}, {1: 4081, 2: 3},
                    {1: 4067, 2: 7, 3: 2})
        sieve = collisions(4095)
        for k in range(1, 5):
            for indices in combinations(range(4), k):
                def read(x):
                    return tuple(table[x].roots[i] for i in indices)
                self.assertEqual(profile(xs, read),
                                 expected[indices[0]] if k == 1 else {1: 4087})
                self.assertEqual(set(unresolved(xs, read)),
                                 set.intersection(*(sieve[ROWS[i]] for i in indices)))
        for field, summary in (("bits", (16, 391, 582445)),
                               ("entry", (42, 390, 567448)),
                               ("diagonal", (2219, 3, 2452))):
            sizes = Counter(getattr(r, field) for r in table.values())
            self.assertEqual((len(sizes), max(sizes.values()),
                              sum(s*(s-1)//2 for s in sizes.values())), summary)
        self.assertEqual(table[10].diagonal, table[11].diagonal)
        self.assertNotEqual(table[10].roots, table[11].roots)
        self.assertEqual(table[38].bits[::3], table[42].bits[::3])

    def test_mixed_and_adaptive(self):
        xs = range(9, 4096)
        tests = root_tests()
        costs = []
        for n in ROWS:
            plan = two_step(xs, n, tests)
            costs.append(sum(1 + (tests[n](x) in plan) for x in xs))
            for key, group in fibers(xs, tests[n]).items():
                if len(group) > 1:
                    self.assertEqual(len(set(map(tests[plan[key]], group))), len(group))
        self.assertEqual(costs, [4095, 4107, 4093, 4107])
        bits = {n: lambda x, n=n: x // n % 2 for n in ROWS}
        eq = PairEquation(unresolved(xs, tests[3]), bits)
        self.assertEqual(eq.scores(), {3: 0, 5: 2, 7: 4, 9: 3})
        self.assertEqual(eq.minimum(), [(7,)])
        self.assertEqual(set(eq.remaining([9]).sources), {(38, 42)})
        self.assertIn((145, 168), PairEquation(unresolved(xs, tests[7]), bits)
                      .remaining(ROWS).sources)

    def test_three_fixed_two_adaptive(self):
        xs, rows = range(25, 122), (13, 15, 25)
        tests = root_tests(rows)
        eq = PairEquation(combinations(xs, 2), tests)
        self.assertEqual(eq.minimum(), [rows])
        for a, b in combinations(rows, 2):
            missed = {(x, y) for x, y in combinations(xs, 2)
                      if tests[a](x) == tests[a](y) and tests[b](x) == tests[b](y)}
            self.assertEqual(set(eq.remaining([a, b]).sources), missed)
        self.assertIsNone(two_step(xs, 13, tests))
        plan = two_step(xs, 25, tests)
        self.assertEqual(plan, {tests[25](63): 15, tests[25](68): 13, tests[25](70): 13})
        leaves = {(tests[25](x), tests[plan[tests[25](x)]](x) if tests[25](x) in plan
                   else None) for x in xs}
        self.assertEqual(len(leaves), len(xs))
        # One joint reading determines even the unseen axis entries.
        def both(x):
            return tests[15](x), tests[25](x)
        self.assertEqual(list(unresolved(xs, both)), [(70, 121)])
        self.assertFalse(list(unresolved(xs, both, lambda x: record(x, rows).entry)))
        self.assertNotEqual(record(70, rows).diagonal, record(121, rows).diagonal)

    def test_general_target_and_impossibility(self):
        states = list(product(range(2), repeat=3))
        tests = {i: lambda x, i=i: x[i] for i in range(3)}
        target = lambda x: x[0] ^ x[1]
        eq = PairEquation(unresolved(states, tests[2], target), tests)
        self.assertEqual(eq.minimum(), [(0, 1)])
        self.assertEqual(PairEquation([], tests).minimum(), [()])
        self.assertEqual(PairEquation(eq.frame.labels, {2: tests[2]}).minimum(), [])
        self.assertEqual(two_step(states, 1, tests, tests[1]), {})
        self.assertIsNone(two_step(states, 2, tests, target))
        for subset in ((), (0,), (0, 1), (0, 1, 2)):
            def read(x):
                return x[2], tuple(tests[i](x) for i in subset)
            self.assertEqual(set(eq.remaining(subset).sources),
                             set(unresolved(states, read, target)))

    def test_fiber_lattice(self):
        # Realize the profile independently via incidence vectors.
        groups = list(fibers(range(25, 122), root_tests((25,))[25]).values())
        self.assertEqual(set().union(*map(set, groups)), set(range(25, 122)))
        self.assertEqual(sum(map(len, groups)), 97)
        stages = diagonal_flag(list(map(len, groups)))
        self.assertEqual([(s.rank, s.det_squared) for s in stages],
                         [(0, 1), (91, 1), (94, 8)])
        self.assertEqual(profile(range(25, 122), root_tests((25,))[25]), {1: 91, 2: 3})

    def test_beyond_the_census(self):
        # Independent direct summation plus complete inverses without an upper cap.
        for n, q in ((3, Q(3, 404)), (9, Q(1, 404))):
            self.assertEqual(recover(n, q), [174097, 174151])
            for x in (174097, 174151):
                self.assertEqual(pair(n, x), (q, q))
                self.assertEqual(Q(x // (2*n), 2*direct_edges(x)), q)
        scan = collisions(174151)
        self.assertEqual(scan[3] & scan[9], {(174097, 174151)})
        self.assertEqual(scan[3] & scan[5], {(13951, 13980)})
        for a, b in combinations(ROWS, 2):
            for x, y in scan[a] & scan[b]:
                self.assertLess(x % (2*lcm(a, b)), a)
                self.assertLess(y % (2*lcm(a, b)), a)
                self.assertEqual((x//a)*direct_edges(y), (y//a)*direct_edges(x))

    def test_joint_inverse(self):
        self.assertEqual(joint_ties({3: Q(1, 36), 9: Q(1, 126)}), [42])
        self.assertEqual(joint_ties({3: Q(3, 404), 9: Q(1, 404)}), [174097, 174151])
        self.assertEqual(joint_ties({3: Q(1, 36), 9: Q(1, 108)}), [38])
        self.assertEqual(joint_ties({3: Q(1, 36), 9: Q(1, 127)}), [])
        for rows in ((3,), (3, 5), (3, 9), (13, 15), (3, 5, 7, 9)):
            for x in range(max(rows), 175):
                if any(x // n % 2 for n in rows):
                    continue
                qs = {n: Q(x // (2*n), 2*direct_edges(x)) for n in rows}
                expected = set.intersection(*(set(recover(n, q)) for n, q in qs.items()))
                self.assertEqual(joint_ties(qs), sorted(expected))
        for bad in ({}, {3: 0.1}, {3: -1}, {2: Q(1, 10)}):
            with self.assertRaises(ValueError):
                joint_ties(bad)

    def test_inconsistent_triple(self):
        claims = {3: Q(1, 72), 5: Q(1, 120), 9: Q(1, 216)}
        self.assertEqual([recover(n, q) for n, q in claims.items()],
                         [[920, 930], [904, 930], [904, 920]])
        self.assertEqual([joint_ties(dict(s)) for s in combinations(claims.items(), 2)],
                         [[930], [920], [904]])
        self.assertEqual(joint_ties(claims), [])

    def test_global_second_row(self):
        for x in (12, 38, 42, 332, 506, 51290, 174097):
            q, _ = pair(3, x)
            xs, row = row_three_followup(q)
            self.assertIn(x, xs)
            if row is not None:
                self.assertTrue(all(y // row == 2 for y in xs))
                self.assertEqual(len({pair(row, y) for y in xs}), len(xs))
        self.assertEqual(row_three_followup(Q(1, 36)), ([38, 42], 17))
        self.assertEqual(row_three_followup(Q(1)), ([], None))
        self.assertEqual(row_three_followup(Q(1, 24)), ([13], None))
        self.assertEqual(sum(Q(1, d) for d in range(1, 11)), Q(7381, 2520))
        for x in range(9, 121):
            if x // 3 % 2 == 0:
                self.assertLessEqual(direct_edges(x), 25*(x//6))
        self.assertEqual(collisions(165)[3], {(38, 42)})

    def test_invalid_inputs(self):
        for rows in ((), (3, 3), (2,), (11,)):
            with self.assertRaises(ValueError):
                record(9, rows)
        for bad in (True, 8, 9.0):
            with self.assertRaises(ValueError):
                collisions(bad)
        with self.assertRaises(ValueError):
            row_three_followup(0.01)
