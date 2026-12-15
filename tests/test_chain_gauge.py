from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from random import Random
import unittest

from sympy import Matrix, factorint

from lattice_filtration_equations.chain_gauge import KernelPath, chain_gauge, example
from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel


def inside(level, x):
    return all(a.q == 1 for a in Matrix(level.columns).inv()*Matrix(x))


def at_p(v, p):
    return all(a.denominator % p != 0 for a in v)


def direct(paths, x, p):
    """Apply the sums over points directly. No composed matrices."""
    total = [F(0)]*len(paths[0].steps[-1].target.labels)
    prefixes = individual = True
    for path in paths:
        if path.coefficient == 0:
            continue
        v = x
        for step in path.steps:
            v = tuple(sum(a*b*w for a, b, w in zip(row, v, step.source.weights))
                      for row in step.entries)
            prefixes &= at_p(v, p)
        weighted = [a*path.coefficient for a in v]
        individual &= at_p(weighted, p)
        total = [a+b for a, b in zip(total, weighted)]
    return tuple(total), (prefixes and individual, individual, at_p(total, p))


class ChainGaugeTests(unittest.TestCase):
    def test_independent_losses_at_both_comparisons(self):
        for p in (2, 3, 5):
            for depth in (1, 2, 10):
                a, b = example(p, depth)
                result = chain_gauge(p, a, b)
                n = p**depth
                self.assertEqual(result.combined.operator, ((1, 0),))
                self.assertEqual(result.step_bounds, (2*depth, depth))
                self.assertEqual(result.path_exponents, (depth, depth))
                self.assertEqual(result.exponent, 0)
                self.assertEqual(result.step_residue, ((0, 0),))
                self.assertEqual(result.path_residue, ((0, 0),))
                self.assertEqual(result.prefixes.columns, ((n*n, 0), (0, n)))
                self.assertEqual(result.prefixes.smith, (n, n*n))
                self.assertEqual(result.individual.smith, (1, n))
                self.assertEqual(result.final.smith, (1, 1))
                single = chain_gauge(p, a)
                self.assertEqual(single.step_residue, ((0, 0),))
                self.assertEqual(single.path_residue, ((0, 1),))
                self.assertEqual(single.exponent, depth)
                if depth == 1:
                    self.assertEqual(a.steps[0].integral_source(a.steps[1]).index,
                                     single.prefixes.index)
                    self.assertEqual(single.combined.integral_source().index, n)

    def test_simultaneous_weighted_domains_by_enumeration(self):
        x = MeasuredSet("x", ("a", "b"), (F(1, 2), 3))
        y = MeasuredSet("y", ("A", "B", "C"), (F(1, 3), 2, 1))
        z = MeasuredSet("z", ("point",), (5,))
        f = WeightedKernel(x, y, ((1, 2), (1, F(1, 2)), (-1, 2)))
        g = WeightedKernel(y, z, ((1, -1, 3),))
        h = WeightedKernel(x, z, ((1, -1),))
        paths = (KernelPath(F(3, 2), (f, g)), KernelPath(F(-1, 3), (h,)))
        for p in (2, 3, 5):
            result = chain_gauge(p, *paths)
            levels = (result.prefixes, result.individual, result.final)
            bound = p**2
            counts = [0]*3
            for v in product(range(bound), repeat=2):
                out, conditions = direct(paths, v, p)
                self.assertEqual(out, result.combined.apply(v))
                for i, level in enumerate(levels):
                    self.assertEqual(inside(level, v), conditions[i])
                    counts[i] += conditions[i]
            for i, level in enumerate(levels):
                self.assertEqual(counts[i]*level.index, bound**2)
            self.assertEqual(result.final.denominator, p**max(result.exponent, 0))

    def test_negative_exponents_units_and_tied_terms(self):
        space = MeasuredSet("scalar", ("v",), (F(1, 2),))
        identity = WeightedKernel.identity(space)
        unit = KernelPath(F(9, 2), (identity,))
        a = chain_gauge(3, unit)
        self.assertEqual((a.step_bound, a.path_bound, a.exponent), (-2, -2, -2))
        self.assertEqual(a.step_residue, ((2,),))
        self.assertEqual(a.final.denominator, 1)
        self.assertEqual(chain_gauge(2, unit).final.denominator, 2)
        b = chain_gauge(3, unit, unit)
        self.assertEqual(b.step_residue, ((1,),))
        self.assertEqual(b.exponent, -2)
        c = chain_gauge(3, unit, unit, unit)
        self.assertEqual((c.step_bound, c.path_bound, c.exponent), (-2, -2, -3))
        self.assertEqual(c.path_residue, ((0,),))

    def test_zero_operators_and_support(self):
        a, b = example(3, 1)
        off = chain_gauge(3, replace(a, coefficient=0))
        self.assertEqual((off.step_bound, off.path_bound, off.exponent), (None,)*3)
        self.assertEqual(off.prefixes.index, 1)
        killed = replace(a.steps[1], entries=((0, 0),))
        vanishes = chain_gauge(3, KernelPath(1, (a.steps[0], killed)))
        self.assertEqual(vanishes.step_bound, None)
        self.assertEqual(vanishes.prefixes.index, 27)
        self.assertEqual(vanishes.individual.index, 1)
        cancel = chain_gauge(3, b, replace(b, coefficient=-1))
        self.assertEqual((cancel.step_bound, cancel.path_bound, cancel.exponent), (1, 1, None))
        self.assertEqual(cancel.individual.index, 3)
        self.assertEqual(cancel.final.index, 1)
        x = b.steps[0].source
        project = WeightedKernel(x, x, ((1, 0), (0, 0)))
        complement = WeightedKernel(x, x, ((0, 0), (0, 1)))
        disjoint = chain_gauge(3, KernelPath(1, (project, complement)))
        self.assertEqual((disjoint.step_bound, disjoint.path_bound, disjoint.exponent),
                         (0, None, None))

    def test_sharp_bound_and_rank_deficient_input(self):
        x = MeasuredSet("three", ("x", "y", "z"), (1, 1, 1))
        y = MeasuredSet("two", ("u", "v"), (1, 1))
        z = MeasuredSet("one", ("point",), (1,))
        f = WeightedKernel(x, y, ((F(1, 2), F(-1, 2), 0), (3, 0, 1)))
        g = WeightedKernel(y, z, ((F(1, 4), 2),))
        a = chain_gauge(2, KernelPath(F(1, 3), (f, g)))
        self.assertEqual((a.step_bound, a.path_bound, a.exponent), (3, 3, 3))
        self.assertEqual(a.step_residue, ((1, 1, 0),))
        self.assertEqual(a.final.smith, (1, 1, 8))
        for v in product(range(8), repeat=3):
            self.assertEqual(inside(a.final, v), (v[0]-v[1]) % 8 == 0)

    def test_seeded_rectangular_operators_and_residues(self):
        # Check the result using ordinary matrix multiplication and prime
        # factorization, independently of the modular propagation algorithm.
        rng = Random(162)

        def space(name):
            size = rng.randint(1, 3)
            masses = tuple(F(rng.randint(1, 4), rng.randint(1, 4)) for _ in range(size))
            return MeasuredSet(name, tuple(map(str, range(size))), masses)

        def scalar():
            return F(rng.randint(-6, 6), rng.randint(1, 6))

        def arrow(x, y):
            entries = tuple(tuple(scalar() for _ in x.labels) for _ in y.labels)
            return WeightedKernel(x, y, entries)

        def order(a, p):
            return factorint(abs(int(a.p))).get(p, 0) - factorint(int(a.q)).get(p, 0)

        for _ in range(300):
            p = rng.choice((2, 3, 5, 7))
            x, y, z = space("x"), space("y"), space("z")
            a, b, c = arrow(x, y), arrow(y, z), arrow(x, z)
            u, v = scalar(), scalar()
            report = chain_gauge(p, KernelPath(u, (a, b)), KernelPath(v, (c,)))
            expected = Matrix(b.operator)*Matrix(a.operator)*u + Matrix(c.operator)*v
            self.assertEqual(Matrix(report.combined.operator), expected)
            exponent = max((-order(entry, p) for entry in expected if entry), default=None)
            self.assertEqual(report.exponent, exponent)
            for residue, bound in ((report.step_residue, report.step_bound),
                                   (report.path_residue, report.path_bound)):
                self.assertEqual(any(a for row in residue for a in row),
                                 exponent is not None and bound == exponent)
            self.assertEqual(report.final.denominator, p**max(0, exponent or 0))

    def test_validation(self):
        a, b = example()
        for p in (0, 1, 9, -3, 3.0, True):
            with self.assertRaises(ValueError):
                chain_gauge(p, a)
            with self.assertRaises(ValueError):
                example(p)
        with self.assertRaises(ValueError):
            example(3, False)
        for coeff in (0.25, False, "3"):
            with self.assertRaises(ValueError):
                KernelPath(coeff, a.steps)
        for steps in ((), (3,), a.steps[::-1]):
            with self.assertRaises(ValueError):
                KernelPath(1, steps)
        for paths in ((), (b.steps[0],), (a, KernelPath(0, (a.steps[0],)))):
            with self.assertRaises(ValueError):
                chain_gauge(3, *paths)


if __name__ == "__main__":
    unittest.main()
