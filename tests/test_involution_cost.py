"""Independent congruence, rank and metric tests for an involutive pair."""
from fractions import Fraction as F
from itertools import combinations, product
import unittest

from lattice_filtration_equations.glue_extension import canonical_ranks
from lattice_filtration_equations.involution_cost import involution_cost

I = ((1, 0), (0, 1))
SIGN = ((1, 0), (0, -1))
SWAP = ((0, 1), (1, 0))


def apply(matrix, v):
    return tuple(sum(a*b for a, b in zip(row, v)) for row in matrix)


def rank(rows):
    if any(a*d != b*c for (a, b), (c, d) in combinations(rows, 2)):
        return 2
    return int(any(a or b for a, b in rows))


class InvolutionTests(unittest.TestCase):
    def test_equal_gain_different_cost_and_flags(self):
        x = F(1, 5)
        a = involution_cost(I, SIGN, [(x, 1)])
        b = involution_cost(I, SIGN, [(x, x)])
        self.assertEqual((a.gain, a.old_index, a.index, a.sum_index), (1, 5, 1, 1))
        self.assertEqual((b.gain, b.old_index, b.index, b.sum_index), (1, 5, 5, 5))
        self.assertEqual(canonical_ranks(a.move.after), (0, 1, 2))
        self.assertEqual(canonical_ranks(b.move.after), (0, 2))
        edges = {("K", "P"), ("K", "N"), ("P", "S"), ("N", "S"),
                 ("S", "T"), ("T", "A"), ("K", "A")}
        for step in (a, b):
            self.assertEqual({(e.source, e.sink) for e in step.equation().operations}, edges)
            for label in ("P", "N"):
                self.assertEqual(step.diagram.path("K", label, "S", "T", "A"),
                                 step.diagram.path("K", "A"))
        self.assertNotEqual(a.diagram.path("T", "A"), b.diagram.path("T", "A"))

    def test_two_cannot_be_cancelled(self):
        # Swapping multiplies (1,3) by 3 mod 8. Neither sign gives this match.
        pair = involution_cost(I, SWAP, [(F(1, 8), F(3, 8))])
        self.assertEqual((pair.gain, pair.old_index, pair.index), (1, 8, 1))
        self.assertEqual((pair.sum_index, pair.dyadic_defect), (2, 2))

    def test_isometric_old_lattices_different_marginals(self):
        # Two orthogonal bases of the same scale. In the rotated chart
        # the reflection has a denominator, invisible to the rank profile.
        a = ((F(1, 5), 0), (0, F(1, 5)))
        b = ((F(3, 25), F(4, 25)), (F(-4, 25), F(3, 25)))
        for rows, marginal in ((a, 1), (b, 25)):
            step = involution_cost(I, SIGN, rows)
            self.assertEqual((step.gain, step.old_index, step.index), (0, 25, marginal))
            self.assertEqual(canonical_ranks(step.move.before), (0, 2))
            # The rows lie in the old enlargement by construction and their
            # area 1/25 equals its covolume, so they really form a basis.
            self.assertEqual(tuple(apply(rows, v) for v in rows),
                             ((F(1, 25), 0), (0, F(1, 25))))

    def test_all_coefficient_kernels_by_residues(self):
        # Include dependent and integral inputs and a non-isometric involution.
        menu = ((0, 0), (1, 0), (0, 2), (-1, 1), (2, 3))
        for d, g, rows in product((3, 4, 6), (SIGN, SWAP, ((1, 1), (0, -1))),
                                  combinations(menu, 2)):
            step = involution_cost(I, g, [(F(a, d), F(b, d)) for a, b in rows])
            self.assertEqual(step.gain, rank(rows + tuple(apply(g, v) for v in rows)) - rank(rows))

            def reduce(v):
                return tuple(a % d for a in v)

            domain = set(product(range(d), repeat=2))
            x = {a: reduce(apply(tuple(zip(*rows)), a)) for a in domain}
            y = {a: reduce(apply(g, v)) for a, v in x.items()}
            old = set(x.values())
            translated = set(y.values())
            self.assertEqual(step.old_index, len(old))
            self.assertEqual(step.index * len(old & translated), len(translated))
            p = {a for a in domain if x[a] == reduce(-b for b in y[a])}
            n = {a for a in domain if x[a] == y[a]}
            s = {reduce((i + k, j + l)) for i, j in p for k, l in n}
            t = {a for a in domain if y[a] in old}
            self.assertTrue({reduce((2*i, 2*j)) for i, j in t} <= s <= t)
            self.assertEqual(step.dyadic_defect * len(s), len(t))
            for path, expected in (("KA", {a for a in domain if x[a] == (0, 0)}),
                                   ("PSTA", p), ("NSTA", n), ("STA", s), ("TA", t)):
                matrix = step.diagram.path(*path).matrix
                self.assertEqual({reduce(apply(matrix, a)) for a in domain}, expected)

    def test_input_validation(self):
        for action in (((2, 0), (0, 1)), ((0, F(1, 2)), (2, 0)), ((1,),), ((True,),)):
            with self.assertRaises(ValueError):
                involution_cost(I, action, [(1, 0)])
        for rows in ([], [(1,)], [(0.5, 0)], [("1/2", 0)], [(False, 1)]):
            with self.assertRaises(ValueError):
                involution_cost(I, SIGN, rows)
        self.assertEqual(involution_cost(I, I, [(0, 0)]).index, 1)
