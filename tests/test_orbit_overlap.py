"""CCXX. Compare residue calculations with explicit tagged site occurrences."""
from collections import Counter
from fractions import Fraction
from math import prod
import unittest

from lattice_filtration_equations import filtration_equations
from lattice_filtration_equations.advanced_examples import matmul, transpose
from lattice_filtration_equations.dual_examples import determinant
from lattice_filtration_equations.orbit_overlap import (
    PeriodOrbit, equal_overlaps, evaluation_flags, five_period_orbit,
)
from lattice_filtration_equations.quantum_supports import MinimumSupports


class OrbitTests(unittest.TestCase):
    def check_directly(self, orbit):
        n = orbit.model.levels
        copies = [{(x + t) % n for x in orbit.sites} for t in range(0, n, 30)]
        hits = Counter(x for copy in copies for x in copy)
        # Compare *every* translate pair and count the union without using residues.
        pairs = [[len(a & b) for b in copies] for a in copies]
        for t, row in enumerate(pairs):
            self.assertEqual(tuple(row), orbit.overlaps[-t:] + orbit.overlaps[:-t])
        self.assertEqual(orbit.moments, (sum(map(len, copies)), sum(map(sum, pairs))))
        self.assertEqual(orbit.stages[-1].rank, len(hits))
        self.assertEqual(orbit.stages[-1].det_squared, prod(hits.values()))
        for stage, c in zip(orbit.stages[1:], sorted(set(hits.values())), strict=True):
            covered = {x for x in hits if hits[x] <= c}
            axes = {sorted(hits)[v.index(1)] for v in stage.basis}
            self.assertEqual(axes, covered)

    def test_six_sites(self):
        orbit = five_period_orbit()
        self.check_directly(orbit)
        self.assertEqual(orbit.overlaps, (6, 0, 1, 1, 0))
        self.assertEqual(orbit.rank_bounds, (Fraction(45, 2), 25))
        self.assertEqual([s.rank for s in orbit.stages], [0, 20, 25])
        self.assertEqual(orbit.stages[-1].det_squared, 32)

    def test_first_two_radii(self):
        for a in (7, 8, 9):
            for b in (1, 2):
                model = MinimumSupports(a, b)
                profiles = {}
                for sites in model.supports():
                    if len(sites) != 4*b + 2:
                        continue
                    orbit = PeriodOrbit(model, sites)
                    first, second = orbit.moments
                    self.assertEqual(profiles.setdefault(second, orbit.profile), orbit.profile)
                    rank = len(orbit.profile) * model.periods
                    self.assertLessEqual(max(orbit.rank_bounds), rank)
                    if b == 1:
                        self.assertEqual(3*first - second, 2*rank)
                self.assertEqual(len(profiles), 2 if b == 1 else 4)

    def test_same_overlaps_and_stage_graph(self):
        left, right = equal_overlaps()
        for orbit in (left, right):
            self.check_directly(orbit)
            self.assertEqual(orbit.moments, (154, 484))
            self.assertEqual(orbit.rank_bounds, (49, 55))
            # Directly check alternating classes and the closing gap.
            xs = orbit.sites
            self.assertTrue(all(x % 30 in (5, 25) for x in xs[::2]))
            self.assertTrue(all(x % 6 == 3 for x in xs[1::2]))
            self.assertGreater(min(y-x for x, y in zip(xs, xs[1:] + (xs[0]+330,))), 14)
        self.assertEqual(left.overlaps, right.overlaps)
        self.assertEqual([s.rank for s in left.stages], [0, 11, 44, 55])
        self.assertEqual([s.rank for s in right.stages], [0, 33, 44, 66])
        a, b = (filtration_equations(o.stages) for o in (left, right))
        self.assertEqual(a.chain_edges, b.chain_edges)
        self.assertEqual(a.transitive_edges, b.transitive_edges)
        self.assertNotEqual(a.stages, b.stages)

    def test_invalid_or_nonminimal(self):
        model = MinimumSupports(7, 1)
        for sites in [(5, 27, 55, 75, 95, 123, 5), (5.0, 27, 55, 75, 95, 123),
                      (5, 9, 55, 75, 95, 123), (5, 21, 39, 55, 75, 95, 111, 135)]:
            with self.assertRaises(ValueError):
                PeriodOrbit(model, sites)

    def test_unimodular_change(self):
        columns = ((1, 1, 1), (5, 55, 95), (25, 3025, 9025))
        old, new = evaluation_flags()
        for flag in (old, new):
            self.assertTrue(flag.canonical)
            evaluated = matmul(flag.basis, columns)
            self.assertEqual(determinant(evaluated), 50*90*40)
            self.assertEqual(matmul(columns, transpose(columns)), flag.gram)
            self.assertEqual(flag.cumulative_det_squared, (1, 3, 12200, 180000**2))
        self.assertEqual(matmul(new.basis, columns)[2], (20, 2970, 8930))
        self.assertEqual(old.quotients, new.quotients)
        self.assertNotEqual(old.basis, new.basis)
