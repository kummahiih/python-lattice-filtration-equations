"""CLXXVII. Exact character values, integral fibers and basis changes."""
from dataclasses import replace
from fractions import Fraction
from itertools import product
from unittest import TestCase

from sympy import Matrix

from lattice_filtration_equations.cube_filtration import CubeStage
from lattice_filtration_equations.quarter_shell import (
    analyse, channels, excess, minimal, sample, typed_paths, wiring)
from lattice_filtration_equations.reference_phase import intensity
from lattice_filtration_equations.saturated_agreement import integral_kernel
from lattice_filtration_equations.semantics import context_equal


def direct(phases, w):
    # Independent character table on the positive and negative points.
    roots = (1, 1j, -1, -1j)
    for row in phases:
        terms = row + tuple(-x for x in row)
        z = sum(c*roots[t % 4] for c, t in zip(w, terms))
        yield int(z.real), int(z.imag)


class ShellTests(TestCase):
    def test_signed_convention_and_reflection(self):
        phases = tuple(product(range(4), repeat=3))
        w = (3, 2, 4, 1, 1, 2)
        observed = sample(phases, w)
        self.assertEqual(observed, tuple(direct(phases, w)))
        flipped = sample(phases, w[3:]+w[:3])
        self.assertNotEqual(observed, flipped)
        self.assertEqual(flipped, tuple((x, -y) for x, y in observed))
        self.assertEqual(list(map(intensity, flipped)), list(map(intensity, observed)))
        self.assertEqual(sample([(-1, 4, 6)], w), sample([(3, 0, 2)], w))
        self.assertEqual(analyse(phases).recover(observed), w)

    def test_graph_and_typed_maps(self):
        p, q = wiring()
        for g in (p, q):
            self.assertEqual(g.sinks, {"positive", "negative"})
            self.assertEqual(g.sources, {"real", "imaginary"})
        self.assertFalse(context_equal(p, q))
        for phases in (minimal(1), minimal(3), ((3, 1, 2),), ((1, 1),)*3):
            f, g = typed_paths(phases)
            self.assertEqual(f, g)
            w = tuple(range(f.source.rank))
            pairs = sample(phases, w)
            self.assertEqual(tuple(Matrix(f.matrix)*Matrix(w)),
                             tuple(x for col in zip(*pairs) for x in col))

    def test_fewest_and_extra_rows(self):
        for n in range(1, 10):
            phases = minimal(n)
            self.assertEqual(len(phases), max(2, n))
            chart = analyse(phases)
            self.assertEqual(chart.factors, (1,)*n+(2,)*n)
            self.assertEqual(chart.kernel, ())
            self.assertEqual(chart.index, 2**n)
            self.assertEqual(excess(phases), 1)
            w = tuple((-1)**i*(10**24+i) for i in range(2*n))
            self.assertEqual(chart.recover(sample(phases, w)), w)
            if n > 1:
                plain = tuple(tuple(int(i != j) for j in range(n)) for i in range(n))
                self.assertEqual(analyse(plain).factors, (1,)*n+(2,)*(n-1)+(2*(n-1),))
                fixed = plain + ((1,)+(0,)*(n-1),)
                self.assertEqual(analyse(fixed).factors, chart.factors)
                self.assertEqual(excess(fixed), 1)
        # A redundant injective schedule can have more than n parity checks.
        extra_parity = analyse(((0, 0), (0, 2), (1, 1), (1, 3)))
        self.assertEqual(extra_parity.factors, (1, 2, 2, 4))

    def test_all_two_axis_pairs(self):
        good = 0
        rows = list(product(range(4), repeat=2))
        for phases in product(rows, repeat=2):
            # A successful pair must read opposite single axes in each channel.
            i, j = (tuple(t % 2 for t in row) for row in phases)
            ok = {i, j} == {(0, 1), (1, 0)}
            self.assertEqual(excess(phases), 1 if ok else None)
            good += ok
        self.assertEqual(good, 32)

    def test_walsh_domains(self):
        chart = analyse(minimal(4))
        self.assertEqual(CubeStage(2, 1).profile, ((1, 1), (2, 3)))
        self.assertEqual(CubeStage(2, 2).profile, ((1, 1), (2, 2), (4, 1)))
        self.assertEqual(chart.index, CubeStage(2, 2).index)
        self.assertNotEqual(chart.factors[-1], CubeStage(2, 2).exponent)

    def test_saturated_kernel_and_nonunique_solution(self):
        for rows in (((0, 0),), ((1, 3), (3, 1)), ((0, 3, 1), (1, 2, 0))):
            n = len(rows[0])
            chart = analyse(rows)
            w = tuple(range(-n, n))
            target = sample(rows, w)
            w0 = chart.solve(target)
            self.assertEqual(sample(rows, w0), target)
            self.assertTrue(chart.kernel)
            with self.assertRaisesRegex(ValueError, "Multiple"):
                chart.recover(target)
            m = typed_paths(rows)[0].matrix
            k = integral_kernel(m, 2*n)
            self.assertEqual(k.rank, len(chart.kernel))
            self.assertEqual(abs(Matrix([k.coordinates(x) for x in chart.kernel]).det()), 1)
            for v in chart.kernel:
                shifted = tuple(x+7*y for x, y in zip(w0, v))
                self.assertEqual(sample(rows, shifted), target)

    def test_inattainable_records(self):
        chart = analyse(((0,), (1,), (1,)))
        with self.assertRaisesRegex(ValueError, "rational"):
            chart.solve([(4, 0), (0, 2), (0, 3)])
        with self.assertRaisesRegex(ValueError, "divisibility"):
            chart.solve([(3, 0), (0, 2), (0, 2)])
        self.assertEqual(chart.recover([(4, 0), (0, 2), (0, 2)]), (3, 1))
        # A singular channel can choose a preimage with suitable parity.
        self.assertEqual(sum(analyse(((0,),)).solve([(1, 0)])), 1)

    def test_certificate_tampering(self):
        c = analyse(minimal(2))
        for corrupt in (replace(c, factors=(1, 1, 1, 4)), replace(c, factors=(1, 0)),
                        replace(c, factors=(True, 1, 2, 2)), replace(c, left=c.left[::-1]),
                        replace(c, right=c.right[1:]), replace(c, phases=((0, True), (1, 0))),
                        replace(c, left=(("1", 0, 0, 0),)+c.left[1:])):
            self.assertFalse(corrupt.verify())
            with self.assertRaises(ValueError):
                corrupt.solve([(0, 0)]*2)
        # Scaling an invisible coordinate preserves U M V but loses saturation.
        s = analyse(((0,),))
        bad = replace(s, right=tuple((a, 2*b) for a, b in s.right))
        self.assertFalse(bad.verify())

    def test_bad_inputs(self):
        for bad in (0, False, -1, 2.0):
            with self.assertRaises(ValueError):
                minimal(bad)
        for bad in ((), ((),), ((1,), (0, 1)), ((1.0,),), (("1",),), ((True,),)):
            with self.assertRaises(ValueError):
                channels(bad)
        for bad in (minimal(13), ((0,),)*65):
            with self.assertRaises(ValueError):
                analyse(bad)
        for bad in ((True, 0), (0,), (0, Fraction(2)), (4, "0")):
            with self.assertRaises(ValueError):
                sample(minimal(1), bad)
        for bad in ([(0, 1)], [(1, 0), (1,)], [(1, 0), (0, False)]):
            with self.assertRaises(ValueError):
                analyse(minimal(1)).solve(bad)
