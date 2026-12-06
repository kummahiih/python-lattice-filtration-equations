from fractions import Fraction as F
from math import prod
import unittest

from sympy import Rational, integrate, symbols

from lattice_filtration_equations.quantization import (
    NormalizedSecondMoment, orthogonal_quantization,
)
from lattice_filtration_equations.packing_covering import orthogonal_radii
from lattice_filtration_equations.transformations import Lattice, change_basis


def diagonal_lattice(entries):
    entries = tuple(entries)
    return Lattice("L", tuple(tuple(g if i == j else 0
                                    for j in range(len(entries)))
                              for i, g in enumerate(entries)))


class QuantizationTests(unittest.TestCase):
    def test_independent_physical_cell_integration(self):
        for lengths in ((F(2, 3),), (F(1), F(2)),
                        (F(1, 2), F(2), F(3))):
            with self.subTest(lengths=lengths):
                n = len(lengths)
                l = diagonal_lattice(a*a for a in lengths)
                x = symbols(f"x0:{n}")
                limits = tuple((v, -Rational(a)/2, Rational(a)/2)
                               for v, a in zip(x, lengths))
                integral = F(integrate(sum(v*v for v in x), *limits))
                volume = prod(lengths)
                q = orthogonal_quantization(l)
                self.assertEqual(q.rank, n)
                self.assertEqual(q.mean_squared_error, integral/volume)
                self.assertEqual(q.mean_squared_error_per_dimension,
                                 integral/(n*volume))
                self.assertEqual(q.squared_covolume, volume**2)
                self.assertEqual(q.squared_covolume, l.det_squared)
                self.assertEqual(q.normalized_second_moment.radicand,
                                 integral**n/(n**n*volume**(n+2)))
                self.assertEqual(q.normalized_second_moment.degree, n)
                self.assertEqual(3*q.mean_squared_error,
                                 orthogonal_radii(l).covering_squared)

    def test_equal_axes_and_dimension(self):
        for n in (1, 2, 5, 10, 20):
            q = orthogonal_quantization(diagonal_lattice((F(7, 3),)*n))
            self.assertEqual(q.mean_squared_error, F(7*n, 36))
            self.assertEqual(q.mean_squared_error_per_dimension, F(7, 36))
            self.assertEqual(q.normalized_second_moment.radicand, F(1, 12)**n)
            self.assertEqual(q.normalized_second_moment.compare(F(1, 12)), 0)

    def test_anisotropy_and_exact_irrational_comparison(self):
        rectangle = orthogonal_quantization(diagonal_lattice((1, 4)))
        self.assertEqual(rectangle.normalized_second_moment.compare(F(5, 48)), 0)
        self.assertEqual(rectangle.normalized_second_moment.compare(F(1, 12)), 1)
        root = orthogonal_quantization(
            diagonal_lattice((1, 2))).normalized_second_moment
        self.assertEqual(root.radicand, F(1, 128))
        self.assertEqual(root.degree, 2)
        self.assertEqual(root.compare(F(1, 12)), 1)
        self.assertEqual(root.compare(F(9, 100)), -1)
        self.assertEqual(root.compare(rectangle.normalized_second_moment), -1)
        self.assertEqual(rectangle.normalized_second_moment.compare(root), 1)
        self.assertEqual(root.compare(NormalizedSecondMoment(F(1, 128)**3, 6)), 0)
        self.assertEqual(root.compare(0), 1)
        self.assertEqual(root.compare(-1), 1)

    def test_rational_rescaling_and_permutation(self):
        entries = (F(2, 3), F(5, 4), F(7))
        q = orthogonal_quantization(diagonal_lattice(entries))
        p = orthogonal_quantization(diagonal_lattice(reversed(entries)))
        s = orthogonal_quantization(diagonal_lattice(F(3, 7)*g for g in entries))
        self.assertEqual(q, p)
        self.assertEqual(s.mean_squared_error, F(3, 7)*q.mean_squared_error)
        self.assertEqual(s.squared_covolume, F(3, 7)**3*q.squared_covolume)
        self.assertEqual(s.normalized_second_moment, q.normalized_second_moment)
        self.assertEqual(s.normalized_second_moment.compare(q.normalized_second_moment), 0)

    def test_invalid_inputs(self):
        l = diagonal_lattice((1, 1))
        chart = change_basis(l, ((1, 1), (0, 1)), "sheared chart")
        for bad in (((1,),), chart.source, Lattice("H", ((2, 1), (1, 2)))):
            with self.assertRaises(ValueError):
                orthogonal_quantization(bad)
        for a, n in ((0, 2), (-1, 2), (True, 2), (0.25, 2),
                     (F(1), True), (F(1), 0), (F(1), -1), (F(1), 2.0)):
            with self.assertRaises(ValueError):
                NormalizedSecondMoment(a, n)
        root = NormalizedSecondMoment(F(1, 128), 2)
        for bad in (True, 0.1, "1/12", None):
            with self.assertRaises(ValueError):
                root.compare(bad)


if __name__ == "__main__":
    unittest.main()
