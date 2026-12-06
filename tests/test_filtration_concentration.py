from dataclasses import replace
from fractions import Fraction as F
import unittest

from sympy import Rational, integrate, symbols

from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.distance_moments import orthogonal_distance_moments
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.equations import filtration_equations
from lattice_filtration_equations.filtration_concentration import orthogonal_filtration_moments
from lattice_filtration_equations.transformations import Lattice, change_basis


def diagonal_lattice(entries):
    entries = tuple(entries)
    return Lattice("L", tuple(tuple(g if i == j else 0
                                    for j in range(len(entries)))
                              for i, g in enumerate(entries)))


class FiltrationConcentrationTests(unittest.TestCase):
    def test_tied_stages_and_original_labels(self):
        l = diagonal_lattice((4, 1, 16, 4))
        p = orthogonal_filtration_moments(l)
        self.assertEqual(p.filtration, rational_filtration(l.gram))
        self.assertEqual(tuple(s.stage for s in p.stages), p.filtration[1:])
        self.assertEqual(tuple(s.axes for s in p.stages), ((1,), (0, 3), (2,)))
        self.assertEqual(tuple(s.rank for s in p.stages), (1, 2, 1))
        self.assertEqual(tuple(s.stage.rank for s in p.stages), (1, 3, 4))
        self.assertEqual(tuple(s.stage.quotient_det_squared for s in p.stages),
                         (F(1), F(16), F(16)))
        self.assertEqual(tuple(s.mean_share for s in p.stages),
                         (F(1, 25), F(8, 25), F(16, 25)))
        self.assertEqual(tuple(s.variance_share for s in p.stages),
                         (F(1, 289), F(32, 289), F(256, 289)))
        self.assertEqual(p.total, orthogonal_distance_moments(l))
        self.assertEqual(p.effective_rank, F(625, 289))
        self.assertEqual(p.relative_variance, F(4, 5)/p.effective_rank)
        e = filtration_equations(p.filtration)
        self.assertEqual(e.chain_edges, frozenset((f"L{i}", f"L{i+1}")
                                                  for i in range(3)))
        self.assertEqual(e.stages["L2"], p.stages[1].stage)

    def test_independent_integrals_and_canonical_polygon(self):
        entries = (F(2, 3), F(5, 4), F(2, 3))
        l = diagonal_lattice(entries)
        p = orthogonal_filtration_moments(l)
        independent = canonical_small_filtration(l.gram)
        self.assertEqual(tuple(s.rank for s in p.filtration),
                         independent.vertices)
        self.assertEqual(tuple(s.det_squared for s in p.filtration),
                         tuple(s.det_squared for s in independent.stages))
        self.assertEqual(tuple(s.quotient_det_squared for s in p.filtration),
                         tuple(s.quotient_det_squared for s in independent.stages))
        u = symbols("u0:3")
        limits = tuple((v, Rational(-1, 2), Rational(1, 2)) for v in u)
        polynomials = []
        for s in p.stages:
            d = sum(Rational(entries[i])*u[i]**2 for i in s.axes)
            polynomials.append(d)
            mean = F(integrate(d, *limits))
            variance = F(integrate(d*d, *limits))-mean**2
            self.assertEqual((s.mean, s.variance), (mean, variance))
            self.assertIs(type(s.mean), F)
            self.assertIs(type(s.variance), F)
        d0, d1 = polynomials
        self.assertEqual(F(integrate(d0*d1, *limits)),
                         p.stages[0].mean*p.stages[1].mean)
        whole = d0+d1
        self.assertEqual(F(integrate(whole, *limits)), p.total.mean)
        self.assertEqual(F(integrate(whole*whole, *limits))-p.total.mean**2,
                         p.total.variance)
        self.assertEqual(sum(s.mean_share for s in p.stages), 1)
        self.assertEqual(sum(s.variance_share for s in p.stages), 1)
        self.assertEqual(p.effective_rank, F(961, 353))

    def test_isotropic_and_dominant_axes(self):
        for n in (1, 2, 4, 10, 20):
            p = orthogonal_filtration_moments(diagonal_lattice((F(7, 3),)*n))
            self.assertEqual(len(p.stages), 1)
            self.assertEqual(p.stages[0].rank, n)
            self.assertEqual(p.effective_rank, n)
            self.assertEqual(p.relative_variance, F(4, 5*n))
            self.assertEqual(p.stages[0].mean_share, 1)
            self.assertEqual(p.stages[0].variance_share, 1)
        p = orthogonal_filtration_moments(diagonal_lattice((1, 1, 1, 100)))
        self.assertEqual(p.effective_rank, F(10609, 10003))
        self.assertGreater(p.effective_rank, 1)
        self.assertLess(p.effective_rank, F(11, 10))
        self.assertGreater(p.stages[-1].variance_share, F(999, 1000))

    def test_rescaling_and_permutation(self):
        g = (F(2, 3), F(5, 4), F(2, 3), F(7))
        a = F(3, 7)
        p = orthogonal_filtration_moments(diagonal_lattice(g))
        scaled = orthogonal_filtration_moments(diagonal_lattice(a*x for x in g))
        perm = (3, 1, 0, 2)
        q = orthogonal_filtration_moments(diagonal_lattice(g[i] for i in perm))
        self.assertEqual(p.effective_rank, scaled.effective_rank)
        self.assertEqual(p.effective_rank, q.effective_rank)
        self.assertEqual(p.relative_variance, scaled.relative_variance)
        for s, t, u in zip(p.stages, scaled.stages, q.stages):
            self.assertEqual(s.axes, t.axes)
            self.assertEqual(set(s.axes), {perm[i] for i in u.axes})
            self.assertEqual(s.rank, t.rank)
            self.assertEqual(t.squared_axis_length, a*s.squared_axis_length)
            self.assertEqual(t.stage.quotient_det_squared,
                             a**s.rank*s.stage.quotient_det_squared)
            self.assertEqual(t.mean, a*s.mean)
            self.assertEqual(t.variance, a*a*s.variance)
            self.assertEqual((s.mean_share, s.variance_share),
                             (t.mean_share, t.variance_share))
            self.assertEqual((s.mean, s.variance), (u.mean, u.variance))

    def test_profile_replay_rejects_nonexact_and_stale_witnesses(self):
        l = diagonal_lattice((4, 1, 16, 4))
        p = orthogonal_filtration_moments(l)
        self.assertTrue(p.verify(l))
        self.assertFalse(p.verify(diagonal_lattice((1, 4, 16, 4))))
        self.assertFalse(replace(p, stages=list(p.stages)).verify(l))
        self.assertFalse(replace(p, filtration=iter(p.filtration)).verify(l))
        self.assertFalse(replace(p, total=replace(
            p.total, maximum=float(p.total.maximum))).verify(l))
        first = p.stages[0]
        for bad in (replace(first, axes=(True,)),
                    replace(first, squared_axis_length=1.0),
                    replace(first, mean_share=F(0)),
                    replace(first, stage=replace(first.stage, quotient_rank=True))):
            self.assertFalse(replace(p, stages=(bad,) + p.stages[1:]).verify(l))
        cube = diagonal_lattice((1, 1))
        q = orthogonal_filtration_moments(cube)
        self.assertTrue(q.verify(cube))
        self.assertFalse(replace(q, effective_rank=2.0).verify(cube))
        self.assertTrue(p.verify(l))

    def test_invalid_charts(self):
        l = diagonal_lattice((1, 1))
        chart = change_basis(l, ((1, 1), (0, 1)), "sheared chart")
        for bad in (((1,),), chart.source, Lattice("H", ((2, 1), (1, 2)))):
            with self.assertRaises(ValueError):
                orthogonal_filtration_moments(bad)


if __name__ == "__main__":
    unittest.main()
