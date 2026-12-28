"""CCXXIV. Independent residue subgroups, cross products and typed paths."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod
import unittest

from lattice_filtration_equations.glue_extension import canonical_ranks
from lattice_filtration_equations.shared_obstructions import extension, select

G = ((1, 0), (0, 1))


def rank(rows):
    if any(a*d != b*c for (a, b), (c, d) in combinations(rows, 2)):
        return 2
    return int(any(a or b for a, b in rows))


def residues(rows, d):
    return {tuple(sum(k*x for k, x in zip(ks, col)) % d
                  for col in zip(*rows))
            for ks in product(range(d), repeat=len(rows))} if rows else {(0, 0)}


def factors(old, new, d):
    # A two-generator finite group has invariant factors (order/exp, exp).
    exponent = next(k for k in range(1, d+1)
                    if all((k*a % d, k*b % d) in old for a, b in new))
    return tuple(x for x in (len(new)//len(old)//exponent, exponent) if x > 1)


class SharedObstructionsTests(unittest.TestCase):
    def test_examples(self):
        for p in (2, 3, 5, 7):
            x = F(1, p)
            first = (x, 0)
            a = extension(G, [first], [(x, 1)])
            b = extension(G, [first], [(0, x)])
            self.assertEqual((a.gain, a.index, a.after.index), (1, 1, p))
            self.assertEqual((b.gain, b.index, b.after.index), (1, p, p*p))
            self.assertEqual((a.projected_factors, b.projected_factors), ((), (p,)))
            self.assertEqual(canonical_ranks(a.after), (0, 1, 2))
            self.assertEqual(canonical_ranks(b.after), (0, 2))
            for move in (a, b):
                self.assertEqual(move.before.inclusion.then(move.relative), move.after.inclusion)
                self.assertEqual({(e.source, e.sink) for e in move.equation().operations},
                                 {("L", "E"), ("E", "F"), ("L", "F")})

    def test_all_small_extensions(self):
        # Denominator four detects the difference between 4 and 2 x 2.
        d = 4
        menu = ((0, 0), (2, 0), (0, 2), (-1, 1), (2, 4), (0, 1))
        def rational(rows):
            return [tuple(F(a, d) for a in row) for row in rows]
        for old in ((), ((0, 0),), ((2, 2),), ((1, -2),), ((2, 0), (0, 2))):
            h = residues(old, d)
            for block in product(menu, repeat=2):
                new = old + block
                k = residues(new, d)
                step = extension(((3, 1), (1, 2)), rational(old), rational(block))
                self.assertEqual((step.old_rank, step.gain), (rank(old), rank(new)-rank(old)))
                self.assertEqual(step.factors, factors(h, k, d))
                self.assertEqual((step.before.index, step.after.index), (len(h), len(k)))
                if not rank(old):
                    projected = factors(h, k, d)
                elif rank(old) == 1:
                    a, b = old[0]
                    vals = {(a*v-b*u)//gcd(a, b) % d for u, v in k}
                    projected = (len(vals),) if len(vals) > 1 else ()
                else:
                    projected = ()
                self.assertEqual(step.projected_factors, projected)
                self.assertEqual(step.old_direction_index * prod(projected), len(k)//len(h))
                for subset in combinations(block, step.gain):
                    actual = len(residues(old + subset, d)) // len(h)
                    self.assertEqual(step.basis_bound % actual, 0)

    def test_extension_need_not_split(self):
        move = extension(G, [(1, 0)], [(F(1, 4), F(1, 2))])
        self.assertEqual((move.factors, move.projected_factors, move.old_direction_index),
                         ((4,), (2,), 2))
        cost_only = extension(G, [(1, 0)], [(F(1, 7), 0)])
        self.assertEqual((cost_only.gain, cost_only.index, cost_only.basis_bound), (0, 7, 1))
        self.assertEqual(extension(G, [], []).factors, ())

    def test_selection(self):
        a, b = F(1, 7), F(1, 3)
        menu = [[(a, 0)], [(0, a)], [(a, 1)]]
        self.assertEqual([(i, s.index) for i, _, s in select(G, menu, 2)], [(0, 7), (2, 1)])
        # 7 costs less than 3 squared, and the third row adds cost but no rank.
        blocks = [[(b, 0)], [(a, 0), (a, 1), (0, F(1, 11))]]
        ((i, rows, step),) = select(G, blocks, 2)
        self.assertEqual((i, rows, step.index), (1, (0, 1), 7))
        self.assertEqual(extension(G, [], blocks[1]).basis_bound, 77)
        self.assertEqual(select(G, [], 0), ())
        with self.assertRaises(ValueError):
            select(G, [[(0, 0)], [(1, 0)]], 2)
        for t in (True, -1, 3, 1.0):
            with self.assertRaises(ValueError):
                select(G, [], t)
        for x in (True, 0.1, "1/2", object()):
            with self.assertRaises(ValueError):
                extension(G, [(0, x)], [])
            with self.assertRaises(ValueError):
                select(G, [[(0, x)]], 1)
        with self.assertRaises(ValueError):
            extension(G, [], [(1,)])

    def test_greedy_can_miss_sharing(self):
        menu = [[(0, F(1, 2))], [(F(1, 3), 0)], [(F(1, 3), 1)]]
        greedy = select(G, menu, 2)
        self.assertEqual(prod(move.index for _, _, move in greedy), 6)
        pair = extension(G, [], menu[1] + menu[2])
        self.assertEqual((pair.gain, pair.index), (2, 3))

    def test_canonical_steps_can_disappear_and_return(self):
        a, b, c = (F(1, 2), 0), (0, F(1, 2)), (F(1, 4), 0)

        def steps(*rows):
            return len(canonical_ranks(extension(G, [], rows).after)) - 2

        self.assertEqual(steps(b, c) - steps(b), 0)
        self.assertEqual(steps(a, b, c) - steps(a, b), 1)
        self.assertEqual(steps(a) - steps(), 1)
        self.assertEqual(steps(a, b) - steps(b), -1)

    def test_worst_embedding_is_not_submodular(self):
        # Both lifts of sqrt(2) mod 7 give a simple zero of exactly
        # one of 3 ± sqrt(2). Their product is 7, so its valuation is 1.
        roots = [r for r in range(7) if r*r % 7 == 2]
        profiles = [tuple(int((3 + s*r) % 7 == 0) for s in (1, -1, 1))
                    for r in roots]
        self.assertCountEqual(profiles, [(1, 0, 1), (0, 1, 0)])

        def cost(*indices):
            return max(sum(v[i] for i in indices) for v in profiles)

        self.assertLess(cost(0, 1) + cost(1, 2), cost(1) + cost(0, 1, 2))
