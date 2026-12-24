"""DSP I. Check a sampled one-pole filter against finite convolutions and lattices."""

from dataclasses import FrozenInstanceError
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.sampled_filter import OnePole, record_indices


class SampledFilterTests(unittest.TestCase):
    def test_finite_convolution_and_integrality(self):
        for p, q in ((1, 2), (2, 5), (3, 4)):
            pole = OnePole(p, q)
            a = F(p, q)
            for n in range(5):
                for xs in product(range(-2, 3), repeat=n):
                    ys = tuple((1-a)*sum(a**(j-i)*xs[i] for i in range(j+1))
                               for j in range(n))
                    out = pole.outputs(iter(xs))
                    self.assertEqual(out, ys)
                    self.assertTrue(all(type(y) is F for y in out))
                    numerator = sum(p**(n-1-i)*q**i*x for i, x in enumerate(xs))
                    self.assertEqual(pole.residue(iter(xs)), numerator % q**n)
                    integral = all(y.denominator == 1 for y in ys)
                    self.assertEqual(integral, not ys or ys[-1].denominator == 1)
                    w = pole.coordinates(iter(xs))
                    if integral:
                        self.assertEqual(w, tuple(y/(q-p) for y in ys))
                        self.assertTrue(all(type(z) is int for z in w))
                    else:
                        self.assertIsNone(w)

    def test_chronology_gain_and_roundoff(self):
        pole = OnePole(2, 5)
        self.assertEqual(pole.outputs((5, -2)), (3, 0))
        self.assertEqual(pole.coordinates((5, -2)), (1, 0))
        self.assertEqual(pole.coordinates((10, -19, 11)), (2, -3, 1))
        self.assertEqual(pole.outputs((10, -19, 11)), (6, -9, 3))
        self.assertIsNone(pole.coordinates((-2, 5)))
        self.assertIsNone(pole.coordinates((5, 0)))
        self.assertEqual(pole.residue((1, 0)), 2)  # Before multiplying by the gain 3.
        half = OnePole(1, 2)
        # Dropping the carry from the integral first step gives a false zero.
        self.assertEqual(half.residue((2, 0)), 2)
        self.assertEqual(half.residue((2, -1)), 0)
        ones = (1,)*80
        self.assertEqual(half.outputs(ones)[-1], 1 - F(1, 2**80))
        self.assertIsNone(half.coordinates(ones))

    def test_bases_and_coset_count(self):
        for p, q, n in ((1, 2, 1), (2, 5, 3), (3, 4, 4), (5, 6, 2)):
            pole = OnePole(p, q)
            # Every word of base-q digits represents a distinct residue.
            residues = {pole.residue(xs) for xs in product(range(q), repeat=n)}
            self.assertEqual(residues, set(range(q**n)))
            inputs, outputs = pole.input_basis(n), pole.output_basis(n)
            self.assertTrue(all(type(x) is int for row in inputs for x in row))
            self.assertTrue(all(type(y) is F for row in outputs for y in row))
            self.assertEqual(Matrix(inputs).det(), q**n)
            self.assertEqual(Matrix(outputs).det(), F(q-p, q)**n)
            self.assertEqual(Matrix(inputs)*Matrix(outputs), (q-p)*Matrix.eye(n))
            for i, row in enumerate(inputs):
                unit = tuple(int(i == j) for j in range(n))
                self.assertEqual(pole.coordinates(row), unit)
                self.assertEqual(outputs[i], pole.outputs(unit))
                self.assertEqual(pole.outputs(row), tuple((q-p)*x for x in unit))

    def test_rank_two_tied_slopes(self):
        for p, q in ((1, 2), (2, 5), (4, 5)):
            pole = OnePole(p, q)
            for basis, sign, scale in ((pole.input_basis(2), -1, 1),
                                       (pole.output_basis(2), 1, F(q-p, q*q)**2)):
                gram = tuple(tuple(sum(x*y for x, y in zip(u, v)) for v in basis)
                             for u in basis)
                self.assertEqual(Matrix(gram), scale*Matrix(
                    [[p*p+q*q, sign*p*q], [sign*p*q, q*q]]))
                self.assertEqual([s.rank for s in rational_filtration(gram)], [0, 2])

    def test_signed_port_energy(self):
        for p, q in ((1, 2), (2, 5), (7, 9)):
            pole = OnePole(p, q)
            for x, y in product((0, -3, F(4, 7)), repeat=2):
                v, g = pole.ports(x, y)
                self.assertIs(type(v), F)
                self.assertIs(type(g), F)
                self.assertEqual(q*v, p*y + (q-p)*x)
                self.assertEqual((q*g)**2 + (q*q-p*p)*v*v,
                                 ((q-p)*x)**2 + (q*q-p*p)*y*y)
                # Reversing the reflected port would also pass the energy test.
                self.assertEqual(q*g, q*y - p*v)
        self.assertEqual(OnePole(2, 5).ports(5, 0), (3, F(-6, 5)))

    def test_integral_ports_and_slope_boundary(self):
        for p, q in ((1, 2), (3, 5), (2, 3)):
            pole = OnePole(p, q)
            basis = Matrix(pole.port_basis())
            # Both output denominators divide q^2, so the square is exhaustive.
            period = q*q
            allowed = set()
            for u, y in product(range(period), repeat=2):
                g, v = pole.reflect(u, y)
                self.assertEqual(q*v, q*u+p*y)
                self.assertEqual(q*g, q*y-p*v)
                if g.denominator == v.denominator == 1:
                    allowed.add((u, y))
            self.assertEqual(len(allowed), period)
            self.assertEqual(abs(basis.det()), period)
            self.assertTrue(all(tuple(x % period for x in row) in allowed
                                for row in basis.tolist()))
            metric = Matrix.diag(1, 1 - F(p, q)**2)
            self.assertEqual(Matrix(pole.port_gram()), basis*metric*basis.T)
            self.assertNotEqual(Matrix(pole.port_gram()), basis*basis.T)
            flag = rational_filtration(pole.port_gram())
            self.assertEqual([s.rank for s in flag], [0, 1, 2] if 5*p > 3*q else [0, 2])
            if 5*p > 3*q:
                self.assertEqual(flag[1].basis, ((1, 1),))

    def test_changing_sampling_interval(self):
        half, third, two_thirds = OnePole(1, 2), OnePole(1, 3), OnePole(2, 3)
        self.assertEqual(record_indices(()), (1, 1))
        self.assertEqual(record_indices((half, two_thirds)), (3, 6))
        self.assertEqual(record_indices((two_thirds, half)), (6, 6))
        self.assertEqual(two_thirds.ports(-1, half.outputs((1,))[0])[0], 0)
        for sections in product((half, third, two_thirds), repeat=3):
            # Enumerate the finite group generated by fractional impulse traces.
            traces = {(F(0),)*3}
            for i in range(3):
                column = []
                state = F(0)
                for j, section in enumerate(sections):
                    pole = F(section.p, section.q)
                    state = pole*state + (1-pole)*int(i == j)
                    column.append(state)
                multiples = set()
                vector = (F(0),)*3
                while vector not in multiples:
                    multiples.add(vector)
                    vector = tuple((x+y) % 1 for x, y in zip(vector, column))
                traces = {tuple((x+y) % 1 for x, y in zip(a, b))
                          for a in traces for b in multiples}
            self.assertEqual(record_indices(iter(sections)),
                             (len({t[-1] for t in traces}), len(traces)))

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            record_indices([F(1, 2)])
        for p, q in ((0, 2), (-1, 2), (1, 1), (3, 2), (2, 4), (True, 2),
                     (1, 2.0), (F(1), 2), (1, F(2))):
            with self.assertRaises(ValueError):
                OnePole(p, q)
        pole = OnePole(2, 5)
        with self.assertRaises(FrozenInstanceError):
            pole.p = 1
        for basis in (pole.input_basis, pole.output_basis):
            for bad in (0, -1, True, 2.0, F(2)):
                with self.assertRaises(ValueError):
                    basis(bad)
        for method in (pole.outputs, pole.residue, pole.coordinates):
            for bad in (True, 1.0, F(1), F(2, 3)):
                with self.assertRaises(ValueError):
                    method(iter((1, bad)))
        for bad in (True, 1.0, "2"):
            for args in ((bad, 0), (0, bad)):
                for method in (pole.ports, pole.reflect):
                    with self.assertRaises(ValueError):
                        method(*args)
