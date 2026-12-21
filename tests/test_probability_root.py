"""Cross-check the marked filtrations against graph enumeration and boundary counts."""
from fractions import Fraction
import unittest

from lattice_filtration_equations import canonical_filtration
from lattice_filtration_equations.probability_root import (
    fractional_reading, jump_filter, rank_bit, ranks, root_filter,
)
from lattice_filtration_equations.sieve_family import network
import verify_sieve_mean_square as paper


class RootTests(unittest.TestCase):
    def test_graph_to_flag(self):
        for N in range(3, 65):
            degrees, rows = paper._graph(N)
            flag = root_filter(N)
            self.assertEqual(flag.mass, sum(degrees.values()))
            self.assertEqual(len(flag.entry), 2*len(rows))
            for n, reports in rows.items():
                retained, deleted = flag.origins[n]
                self.assertEqual(retained, {a for a, status in reports if status})
                self.assertEqual(deleted, {a for a, status in reports if not status})
                r, d, _, _ = paper._counts(reports)
                self.assertEqual(flag.probabilities(n),
                                 (Fraction(r, flag.mass)**2, Fraction(d, flag.mass)**2))
                self.assertEqual(flag.bit(n), r-d)
                self.assertEqual(rank_bit(N, n), r-d)
                self.assertEqual(fractional_reading(N, n), Fraction(N % n, n))

    def test_pair_frame_including_empty_axes(self):
        for N in range(3, 21):
            flag = root_filter(N, histories=True)
            for i, n in enumerate(flag.origins):
                r, d, same, different = paper.row_counts(N, n)
                self.assertEqual((flag.gram[2*i][2*i], flag.gram[2*i+1][2*i+1]),
                                 (1+same, 1+different))
                self.assertEqual(flag.bit(n), r-d)
                self.assertTrue(all(not x for j, x in enumerate(flag.gram[2*i])
                                    if j != 2*i))
        self.assertEqual(root_filter(12, [9]).origins[9], ({1}, set()))
        self.assertEqual(root_filter(12, [9]).gram, ((2, 0), (0, 1)))

    def test_existing_filter_and_dyadic_readout(self):
        walk, flag = network(12, 0), root_filter(12)
        self.assertEqual(ranks(flag.stages), (0, 3, 8, 10))
        self.assertEqual(flag.mass, len(walk.arcs))
        for n in flag.origins:
            self.assertEqual(walk.projector(n).then(walk.projector(2)), walk.projector(2*n))
            self.assertEqual(flag.bit(n), walk.ranks(n)[-1] - 2*walk.ranks(2*n)[-1])
        self.assertEqual(rank_bit(3, 5), 0)
        read = lambda N, n: root_filter(N, [n]).bit(n)
        self.assertEqual(fractional_reading(12, 5, read), Fraction(2, 5))
        self.assertEqual(fractional_reading(15, 5, read), 0)

    def test_jumps_from_flag_changes(self):
        X = 12
        flags = {N: root_filter(N) for N in range(X, 2*X)}
        j = jump_filter(X, 4)
        for t in range(X+1, 2*X):
            for n in range(3, t+1, 2):
                previous = flags[t-1].bit(n) if n < t else 0
                delta = flags[t].bit(n) - previous
                self.assertEqual(delta, int((n, t) in j.odd) - int((n, t) in j.even))
        self.assertTrue({(3, 15), (5, 15), (15, 15)} <= j.odd)

    def test_gram_and_index(self):
        for X in range(4, 33):
            for T in (2, Fraction(5, 2), 3, 5, X):
                j = jump_filter(X, T)
                a, b = paper.jump_gram(X, T)
                self.assertEqual(j.gram, ((a, b), (b, a)))
                self.assertTrue(j.inclusion.is_isometric_embedding)
                self.assertFalse(j.inclusion.is_isometric_isomorphism)
                self.assertEqual(j.inclusion.source.det_squared,
                                 4*j.inclusion.target.det_squared)
                self.assertTrue(0 < len(j.even) < len(j.odd) <= 4*len(j.even))
                self.assertEqual(ranks(j.stages), (0, 2))
                self.assertEqual(ranks(j.saturated_stages), (0, 1, 2))
                self.assertEqual(j.saturated_stages[1].basis, ((0, 1),))
        self.assertEqual(jump_filter(6, 2).gram, ((5, -3), (-3, 5)))
        # Artificial class counts (5,1) violate the bound. A line now enters.
        self.assertEqual(ranks(canonical_filtration(((6, -4), (-4, 6)))), (0, 1, 2))

    def test_invalid_inputs(self):
        for args in ((2, None), (6, []), (6, [1]), (6, [4]), (6, [7]), (6, [3, 3])):
            with self.assertRaises(ValueError):
                root_filter(*args)
        for args in ((3, 2), (4, 1), (12, 2.0), (12.0, 2)):
            with self.assertRaises(ValueError):
                jump_filter(*args)
        for args in ((-1, 3), (3, 2), (12, 3.0)):
            with self.assertRaises(ValueError):
                rank_bit(*args)
