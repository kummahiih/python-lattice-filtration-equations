from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
import unittest

from lattice_filtration_equations.shell_counts import orthogonal_shell_counts
from lattice_filtration_equations.transformations import Lattice, change_basis


def diagonal_lattice(entries):
    entries = tuple(entries)
    return Lattice("L", tuple(tuple(g if i == j else 0
                                    for j in range(len(entries)))
                              for i, g in enumerate(entries)))


class ShellCountTests(unittest.TestCase):
    def test_independent_small_box_enumeration(self):
        for entries, bound in (((F(1, 2),), F(11, 4)),
                               ((F(2, 3), F(5, 4)), F(7, 2)),
                               ((F(1), F(2), F(3)), F(8))):
            with self.subTest(entries=entries, bound=bound):
                l = diagonal_lattice(entries)
                shells = orthogonal_shell_counts(l, bound)
                # All these fixtures have coordinates of magnitude at most 4:
                # a coordinate of magnitude 5 alone exceeds the cutoff.
                self.assertGreater(25*min(entries), bound)
                reference = Counter()
                for v in product(range(-4, 5), repeat=len(entries)):
                    s = sum((g*x*x for g, x in zip(entries, v)), F(0))
                    if s <= bound:
                        reference[s] += 1
                self.assertEqual(shells.counts, tuple(
                    reference[F(k, shells.scale)]
                    for k in range(int(bound*shells.scale)+1)))
                self.assertEqual(shells.ball_count(bound), sum(reference.values()))
                for s in reference:
                    self.assertEqual(shells.shell_count(s), reference[s])

    def test_unit_lattice_low_shell_combinatorics(self):
        for n in (4, 10, 20):
            l = diagonal_lattice((1,)*n)
            shells = orthogonal_shell_counts(l, 4)
            self.assertEqual(shells.counts, (1, 2*n, 4*comb(n, 2),
                             8*comb(n, 3), 2*n+16*comb(n, 4)))
            self.assertTrue(all(type(c) is int for c in shells.counts))
            self.assertEqual(shells.ball_count(0), 1)
            self.assertEqual(shells.shell_count(F(1, 2)), 0)
            self.assertEqual(shells.ball_count(F(3, 2)), 1+2*n)

    def test_rational_grid_and_cutoff(self):
        l = diagonal_lattice((F(1, 2), F(3, 2)))
        shells = orthogonal_shell_counts(l, F(7, 4))
        self.assertEqual(shells.scale, 2)
        self.assertEqual(shells.counts, (1, 2, 0, 2))
        self.assertEqual(shells.shell_count(F(7, 4)), 0)
        self.assertEqual(shells.ball_count(F(7, 4)), 5)
        self.assertEqual(shells.shell_count(1), 0)
        with self.assertRaises(ValueError):
            shells.ball_count(2)
        with self.assertRaises(ValueError):
            shells.shell_count(2)
        self.assertEqual(orthogonal_shell_counts(l, 0).counts, (1,))

    def test_permutation_and_rescaling(self):
        entries = (F(2, 3), F(3, 5), F(2))
        l = diagonal_lattice(entries)
        base = orthogonal_shell_counts(l, 4)
        self.assertEqual(base, orthogonal_shell_counts(
            diagonal_lattice(reversed(entries)), 4))
        scaled = orthogonal_shell_counts(
            diagonal_lattice(F(3, 2)*g for g in entries), 6)
        for k in range(len(base.counts)):
            s = F(k, base.scale)
            self.assertEqual(base.shell_count(s), scaled.shell_count(F(3, 2)*s))
        self.assertEqual(base.ball_count(4), scaled.ball_count(6))

    def test_budgets_and_invalid_inputs(self):
        l = diagonal_lattice((1, 1))
        with self.assertRaisesRegex(ValueError, "degree"):
            orthogonal_shell_counts(l, 4, max_degree=3)
        # Each active factor at degree 4 visits 5+4+1 = 10 entries.
        with self.assertRaisesRegex(ValueError, "update"):
            orthogonal_shell_counts(l, 4, max_updates=19)
        self.assertEqual(orthogonal_shell_counts(l, 4, max_degree=4,
                                               max_updates=20).counts,
                         (1, 4, 4, 0, 4))
        self.assertEqual(orthogonal_shell_counts(
            diagonal_lattice((10, 20)), 1, max_updates=1).counts, (1, 0))
        shells = orthogonal_shell_counts(l, 4)
        for bad in (True, False, -1, 0.5, "1/2", None):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    orthogonal_shell_counts(l, bad)
                with self.assertRaises(ValueError):
                    shells.shell_count(bad)
                with self.assertRaises(ValueError):
                    shells.ball_count(bad)
        for bad in (True, 0, -1, 3.0):
            with self.subTest(budget=bad):
                with self.assertRaises(ValueError):
                    orthogonal_shell_counts(l, 4, max_degree=bad)
                with self.assertRaises(ValueError):
                    orthogonal_shell_counts(l, 4, max_updates=bad)
        chart = change_basis(l, ((1, 1), (0, 1)), "sheared chart")
        for bad in (((1,),), chart.source, Lattice("H", ((2, 1), (1, 2)))):
            with self.assertRaises(ValueError):
                orthogonal_shell_counts(bad, 4)


if __name__ == "__main__":
    unittest.main()
