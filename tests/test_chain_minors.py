from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, prod
from random import Random
import unittest

from sympy import Matrix, factorint

from lattice_filtration_equations.all_prime_flags import global_line, global_middle
from lattice_filtration_equations.chain_gauge import KernelPath
from lattice_filtration_equations.chain_minors import five_losses, minor_bound, optimal_scale
from lattice_filtration_equations.path_lattices import example
from lattice_filtration_equations.simultaneous_flags import ternary_gauss
from lattice_filtration_equations.transformations import identity_matrix
from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel


X = MeasuredSet("line", ("x",), (1,))
Y = MeasuredSet("plane", ("a", "b"), (1, 1))
I = identity_matrix(2)
PAIR = (0, 1)


def route(f, g, c=1):
    return KernelPath(c, (WeightedKernel(X, Y, ((f[0],), (f[1],))),
                          WeightedKernel(Y, X, (g,))))


def two_path_reference(paths):
    # For two vertices only loops and a single two-cycle need be considered.
    # Work with the ordinary rational products, including both crossed arcs.
    def cross(i, j):
        g = paths[i].steps[1].operator[0]
        f = paths[j].steps[0].operator
        return paths[i].coefficient * sum(x*y for x, (y,) in zip(g, f))

    cycles = [(cross(0, 0), 1), (cross(1, 1), 1), (cross(0, 1)*cross(1, 0), 2)]
    profiles = []
    support = set()
    for q, n in cycles:
        if q:
            num = factorint(abs(q.numerator))
            den = factorint(q.denominator)
            support.update(num)
            support.update(den)
            profiles.append((num, den, n))
    if not profiles:
        return None
    return prod((Q(p)**max(-((a.get(p, 0)-b.get(p, 0))//n) for a, b, n in profiles)
                 for p in support), start=Q(1))


class MinorTests(unittest.TestCase):
    def test_gauss_flag_costs_and_incomparable_scales(self):
        data = ternary_gauss()
        def solve(c):
            return global_line(c, data.base.target, data.direction, *data.paths)
        self.assertIsNone(solve(gcd(27, 30)).index)
        for B, expected in [(None, 3), (I, 9)] + [
                (solve(c).inclusion.matrix, c) for c in (27, 30, 225)]:
            m = minor_bound(B, PAIR, PAIR, *data.paths)
            self.assertEqual((m.minimum.scale, m.minimum.base.index), (3, 3))
            self.assertEqual((m.ledger.value, m.ledger.finite_product), (Q(1, 9), 9))
            self.assertEqual(m.fixed_scale, expected)
            self.assertEqual(m.factors, ((expected//3)**2, 1, 1, 1, 1))
            self.assertTrue(m.verifies(B, PAIR, PAIR, *data.paths))
        # Unimodular change of the optimal *basis* preserves the tight scale.
        self.assertEqual(minor_bound(((1, -1), (2, 1)), PAIR, PAIR, *data.paths).normalized, 1)

    def test_all_five_factors_and_independent_minor_scan(self):
        paths = five_losses()
        m = minor_bound(identity_matrix(4), (0, 2), PAIR, *paths)
        self.assertEqual(m.minimum.scale, 9)
        self.assertIn((3, Q(3, 2), (0, 1, 0)), m.minimum.witnesses)
        self.assertEqual(m.factors, (9, 81, 9, 2, 3))
        self.assertEqual(m.normalized, 39366)
        total = sum((p.coefficient*Matrix(p.steps[1].operator)*Matrix(p.steps[0].operator)
                     for p in paths), Matrix.zeros(3, 2))
        minors = [int(total.extract(pair, PAIR).det()) for pair in combinations(range(3), 2)]
        self.assertEqual(minors, [18, 54, 0])
        self.assertEqual(gcd(*minors), m.sum_content**2 * prod(m.smith))
        other = minor_bound(None, (2, 0), PAIR, *paths)
        self.assertEqual((other.ledger.value, other.factors), (-54, (1, 81, 9, 2, 3)))

    def test_no_cycle_and_cycle_without_nonzero_composites(self):
        left = route((1, 0), (0, Q(1, 2)))
        right = route((0, 1), (Q(1, 3), 0))
        self.assertIsNone(optimal_scale(left).scale)
        self.assertIsNone(optimal_scale(replace(left, coefficient=0)).scale)
        self.assertIsNotNone(global_middle(Q(1, 101), left).columns)
        self.assertEqual(optimal_scale(left, right).scale, 6)
        for paths in ((left,), (left, right), example()):
            with self.assertRaisesRegex(ValueError, "nonzero minor"):
                minor_bound(I, (0,), (0,), *paths)

    def test_different_primes_need_different_cycles(self):
        x = route((1, 0), (1, 0), Q(1, 2))
        y = route((0, 1), (0, 1), Q(1, 3))
        m = minor_bound(None, (0,), (0,), x, y)
        self.assertEqual(m.minimum.witnesses, ((2, 1, (0, 0)), (3, 1, (1, 1))))
        self.assertEqual((m.fixed_scale, m.ledger.value, m.normalized), (6, Q(5, 6), 5))

    def test_negative_cost_and_masses(self):
        u = MeasuredSet("input", ("x",), (Q(1, 5),))
        v = MeasuredSet("middle", ("a",), (Q(3, 4),))
        p = KernelPath(-2, (WeightedKernel(u, v, ((10,),)), WeightedKernel(v, X, ((2,),))))
        m = minor_bound(((7,),), (0,), (0,), p)
        self.assertEqual((m.ledger.value, m.minimum.scale, m.normalized), (-6, Q(1, 6), 1))
        self.assertIsNone(global_middle(Q(1, 12), p).index)
        self.assertEqual(global_middle(Q(5, 6), p).index, 1)

    def test_seeded_direct_cycle_products(self):
        rng = Random(167)
        def number():
            return Q(rng.randrange(-3, 4), rng.choice((1, 2, 3, 6)))
        for _ in range(60):
            paths = tuple(route((number(), number()), (number(), number()), number()) for i in PAIR)
            result = optimal_scale(*paths)
            self.assertEqual(result.scale, two_path_reference(paths))
            if result.scale is not None:
                self.assertIsNone(global_middle(result.scale/2, *paths).index)
                self.assertIsNotNone(global_middle(3*result.scale, *paths).index)

    def test_tampering_and_invalid_data(self):
        x = route((1, 2), (1, 0))
        args = I, (0,), (0,), x
        m = minor_bound(*args)
        for bad in (replace(m, factors=(1, 1, 1, 1, True)), replace(m, fixed_scale=1.0),
                    replace(m, smith=(2,)), replace(m, ledger=replace(m.ledger, valuations=((2, 1),)))):
            self.assertFalse(bad.verifies(*args))
        forged = replace(m.minimum.base, columns=((1, 0), (0, True)))
        self.assertFalse(replace(m, minimum=replace(m.minimum, base=forged)).verifies(*args))
        for basis in (((1, 0), (0, 0)), ((Q(1, 2), 0), (0, 1)), ((1,),)):
            with self.assertRaises(ValueError):
                minor_bound(basis, (0,), (0,), x)
        for indices in ((), (0, 0), (1,), (-1,), (True,), (0.0,)):
            with self.assertRaises(ValueError):
                minor_bound(I, indices, (0,), x)
        with self.assertRaisesRegex(ValueError, "square"):
            minor_bound(None, (0,), PAIR, *five_losses())
        for paths in ((), (KernelPath(1, (x.steps[0],)),), (x, *five_losses())):
            with self.assertRaises(ValueError):
                optimal_scale(*paths)
        with self.assertRaisesRegex(ValueError, "toy bound"):
            optimal_scale(replace(x, coefficient=10**8+1))
