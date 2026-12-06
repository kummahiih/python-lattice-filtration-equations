from fractions import Fraction as F
import unittest

from sympy import Rational, integrate, symbols

from lattice_filtration_equations.distance_moments import (
    DistanceMoments, ShellProbabilityBounds, orthogonal_distance_moments,
    orthogonal_distance_shell,
)
from lattice_filtration_equations.transformations import Lattice, change_basis


def diagonal_lattice(entries):
    entries = tuple(entries)
    return Lattice("L", tuple(tuple(g if i == j else 0
                                    for j in range(len(entries)))
                              for i, g in enumerate(entries)))


class DistanceMomentTests(unittest.TestCase):
    def test_independent_polynomial_integrals(self):
        for entries in ((F(2, 3),), (F(1), F(4)),
                        (F(3, 5), F(2), F(11, 7))):
            with self.subTest(entries=entries):
                u = symbols(f"u0:{len(entries)}")
                # Integrate D and D^2 over the coefficient cube of volume 1.
                d = sum(Rational(g.numerator, g.denominator)*x*x
                        for g, x in zip(entries, u))
                limits = tuple((x, Rational(-1, 2), Rational(1, 2)) for x in u)
                mean = F(integrate(d, *limits))
                variance = F(integrate(d**2, *limits)) - mean*mean
                corner = F(d.subs({x: Rational(1, 2) for x in u}))
                actual = orthogonal_distance_moments(diagonal_lattice(entries))
                self.assertEqual(actual, DistanceMoments(mean, variance, corner))
                self.assertTrue(all(type(x) is F for x in
                                    (actual.mean, actual.variance, actual.maximum)))

    def test_shell_bounds_and_support(self):
        l = diagonal_lattice((1, 4))
        self.assertEqual(orthogonal_distance_moments(l),
                         DistanceMoments(F(5, 12), F(17, 180), F(5, 4)))
        self.assertEqual(orthogonal_distance_shell(l, F(1, 2)),
                         ShellProbabilityBounds(F(28, 45), F(17, 45)))
        self.assertEqual(orthogonal_distance_shell(l, F(1, 100)),
                         ShellProbabilityBounds(F(0), F(1)))
        self.assertEqual(orthogonal_distance_shell(l, 1),
                         ShellProbabilityBounds(F(1), F(0)))

    def test_rank_one_event_with_exact_length_control(self):
        l = diagonal_lattice((1,))
        # D=u^2, |D-1/12| >= 1/48 iff |u| <= 1/4 or |u| >= sqrt(5/48).
        # Instead choose delta=1/12: the outside event is u=0 or
        # |u| >= sqrt(1/6). Its length is at most 1/5 since sqrt(1/6)>2/5.
        # A sharper nontrivial Chebyshev control uses delta=1/8:
        # D >= 5/24, and sqrt(5/24)>9/20, so outside length < 1/10.
        delta = F(1, 8)
        self.assertGreater(F(5, 24), F(9, 20)**2)
        bound = orthogonal_distance_shell(l, delta)
        self.assertEqual(bound.outside_upper_bound, F(16, 45))
        self.assertGreater(bound.outside_upper_bound, F(1, 10))
        self.assertEqual(bound.inside_lower_bound + bound.outside_upper_bound, 1)

    def test_dimension_and_anisotropy(self):
        previous = F(1)
        for n in (4, 10, 20):
            l = diagonal_lattice((1,)*n)
            m = orthogonal_distance_moments(l)
            self.assertEqual(m.mean, F(n, 12))
            self.assertEqual(m.variance, F(n, 180))
            bound = orthogonal_distance_shell(l, m.mean/2).outside_upper_bound
            self.assertEqual(bound, F(16, 5*n))
            self.assertLess(bound, previous)
            previous = bound
        self.assertGreater(orthogonal_distance_moments(
            diagonal_lattice((F(1, 2), F(3, 2)))).variance,
            orthogonal_distance_moments(diagonal_lattice((1, 1))).variance)

    def test_rescaling_and_permutation(self):
        entries = (F(2, 3), F(7, 5), F(11))
        l = diagonal_lattice(entries)
        m = orthogonal_distance_moments(l)
        scaled = diagonal_lattice(9*x for x in entries)
        self.assertEqual(orthogonal_distance_moments(scaled),
                         DistanceMoments(9*m.mean, 81*m.variance, 9*m.maximum))
        self.assertEqual(orthogonal_distance_moments(
            diagonal_lattice(reversed(entries))), m)
        self.assertEqual(orthogonal_distance_shell(l, F(1, 2)),
                         orthogonal_distance_shell(scaled, F(9, 2)))

    def test_invalid_inputs(self):
        l = diagonal_lattice((1, 1))
        for bad in (True, False, 0, -1, F(-1, 7), 0.5, "1/2", None):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                orthogonal_distance_shell(l, bad)
        chart = change_basis(l, ((1, 1), (0, 1)), "sheared chart")
        for bad in (((1,),), chart.source, Lattice("H", ((2, 1), (1, 2)))):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                orthogonal_distance_moments(bad)
            with self.assertRaises(ValueError):
                orthogonal_distance_shell(bad, 1)


if __name__ == "__main__":
    unittest.main()
