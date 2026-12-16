from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from unittest import TestCase

from sympy import Matrix

from lattice_filtration_equations.boundary_theta import (
    boundary_sectors, grounded_counts, matched_pair, unbounded_pair,
)
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.port_lattices import port_lattice
from lattice_filtration_equations.theta_cosets import coset_shell_counts
from lattice_filtration_equations.transformations import Lattice


def direct(k, weights, limit):
    # Right port is grounded. Each individual edge drop is at most sqrt(limit).
    r = isqrt(limit)
    result = Counter()
    for x in range(-2*r, 2*r+1):
        for y in product(range(-r, r+1), repeat=len(weights)):
            energy = sum(w*(x-u)**2 + (k-w)*u*u for w, u in zip(weights, y))
            if energy <= limit:
                result[energy] += 1
    return dict(result)


class BoundaryThetaTests(TestCase):
    def test_equal_response_for_all_masses(self):
        for k, extra in ((8, ()), (9, ()), (9, (6,)), (9, (6, 6)), (14, (2,))):
            a, b = matched_pair(k, extra=extra)
            # All three blocks in the rational function R(t) = D + tI - C'C/(k+t).
            left, right = Matrix(a.laplacian), Matrix(b.laplacian)
            self.assertEqual(left[:2, :2], right[:2, :2])
            self.assertEqual(left[2:, 2:], k*Matrix.eye(3+len(extra)))
            self.assertEqual(left[2:, 2:], right[2:, 2:])
            self.assertEqual(left[:2, 2:]*left[2:, :2], right[:2, 2:]*right[2:, :2])
            self.assertNotEqual(a.extension, b.extension)
            for t in (0, F(7, 11), 3):
                self.assertEqual(a.mass_response(t), b.mass_response(t))

    def test_same_harmonic_metric_first_missing_shell(self):
        a, b = matched_pair()
        self.assertEqual(a.basis, b.basis)
        self.assertEqual(a.basis, ((8, 1), (0, 1)))
        self.assertEqual(a.response[0][0], F(39, 8))
        self.assertEqual(a.interior_factors, b.interior_factors)
        self.assertEqual(a.harmonic_map().source, b.harmonic_map().source)
        self.assertEqual(a.harmonic_map().source.gram, ((145, 23), (23, 5)))
        self.assertEqual(a.recover((1,), (0,), (-39,)), (8, 0, 3, 6, 6))
        self.assertEqual(b.recover((1,), (0,), (-39,)), (8, 0, 4, 4, 7))
        self.assertEqual(grounded_counts(a, 9), {0: 1, 7: 2, 8: 6, 9: 2})
        self.assertEqual(grounded_counts(b, 9), {0: 1, 8: 6, 9: 8})
        sectors = boundary_sectors(a, 7)
        self.assertEqual([s.representative for s in sectors if s.counts().get(7)],
                         [(1, 0), (7, 0)])
        self.assertEqual(sectors[1].interior_shells[0], (F(17, 8), 1))
        self.assertEqual(sectors[1].boundary_shells, ((F(39, 8), 1),))

    def test_direct_edge_sums(self):
        for k in (8, 9, 10, 12):
            for net, weights in zip(matched_pair(k), ((3, 6, 6), (4, 4, 7))):
                self.assertEqual(grounded_counts(net, F(21, 2)), direct(k, weights, 10))

    def test_different_integral_domains_and_flags(self):
        a, b = matched_pair(9, extra=(6,))
        self.assertEqual((a.index, b.index), (3, 9))
        self.assertEqual(a.lift((1, -2)), (1, -2, -1, 0, 0, 0))
        with self.assertRaises(ValueError):
            b.lift((1, -2))
        left, right = a.harmonic_map().source, b.harmonic_map().source
        self.assertEqual(left.gram, ((22, 10), (10, 6)))
        self.assertEqual(right.gram, ((198, 30), (30, 6)))
        self.assertEqual([s.rank for s in rational_filtration(left.gram)], [0, 2])
        flag = rational_filtration(right.gram)
        self.assertEqual([s.rank for s in flag], [0, 1, 2])
        self.assertEqual(flag[1].basis, ((0, 1),))
        self.assertEqual([coset_shell_counts(t, (0, 0), 6)[6] for t in (left, right)], [4, 2])

    def test_unbounded_index_ratio(self):
        for s in (2, 4, 6, 8, 10, 100, 10**8):
            a, b = unbounded_pair(s)
            self.assertEqual(a.response, b.response)
            self.assertEqual(a.mass_response(F(1, 3)), b.mass_response(F(1, 3)))
            self.assertEqual((a.index, b.index), (4, 4*(s*s+1)))
            self.assertEqual(b.harmonic_map().source.det_squared,
                             (s*s+1)**2 * a.harmonic_map().source.det_squared)

    def test_every_port_set_of_weighted_cycle(self):
        edges = [(0, 1, 1), (1, 2, 2), (2, 3, 1), (3, 0, 2), (0, 2, 1)]
        # Compare with the unsplit integral form, including zero-rank sides.
        for size in range(1, 5):
            for ports in combinations(range(4), size):
                p = port_lattice(4, ports[::-1], edges)
                keep = [i for i in range(4) if i != size-1]
                g = tuple(tuple(p.laplacian[i][j] for j in keep) for i in keep)
                ref = coset_shell_counts(Lattice("ground", g), (0,)*3, 10)
                self.assertEqual(grounded_counts(p, 10), ref)
        self.assertEqual(grounded_counts(port_lattice(1, (0,), []), 5), {0: 1})

    def test_nondiagonal_grounded_hermite_chart(self):
        p = port_lattice(5, (0, 1, 2), [(0, 3, 2), (1, 3, 2), (1, 4, 3),
                                         (2, 4, 3), (0, 4, 4)])
        sectors = boundary_sectors(p, 8)
        self.assertEqual(p.basis[:2], ((10, 6, 1), (0, 2, 1)))
        self.assertEqual(len(sectors), 20)
        self.assertEqual(len({s.residue for s in sectors}), 20)
        # Direct integral reference. Each site is at most three edges
        # from ground. For an integer drop z, 2|z| <= 2z^2. The budget is 8.
        expected = Counter()
        for x, y, u, v in product(range(-4, 5), repeat=4):
            q = 2*(x-u)**2+2*(y-u)**2+3*(y-v)**2+3*v**2+4*(x-v)**2
            if q <= 8:
                expected[q] += 1
        self.assertEqual(grounded_counts(p, 8), expected)

    def test_limits_and_exact_inputs(self):
        net, _ = matched_pair()
        for bad in (7.0, False, -1):
            with self.assertRaises(ValueError):
                boundary_sectors(net, bad)
        for limit in (False, 1, 9, 0, -1):
            with self.assertRaises(ValueError):
                grounded_counts(net, 10, max_work=limit)
        for ports in ((0,), range(6)):
            large = port_lattice(6, ports, [(i, i+1, 1) for i in range(5)])
            with self.assertRaises(ValueError):
                boundary_sectors(large, 0)
        for bad in (0, 3, 7.0, True):
            with self.assertRaises(ValueError):
                matched_pair(bad)
            with self.assertRaises(ValueError):
                unbounded_pair(bad)
        with self.assertRaises(ValueError):
            matched_pair(9, extra=("6",))
