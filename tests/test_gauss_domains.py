from dataclasses import replace
from fractions import Fraction
from itertools import product
import unittest

from sympy import Matrix, ZZ, cyclotomic_poly, eye
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

from lattice_filtration_equations import canonical_filtration
from lattice_filtration_equations.gauss_domains import (
    GaussStep, agreement_domain, certified_domain, normalization_domain, trace_gram,
)
from lattice_filtration_equations.matrix_gauss import GaussScale, PrimePlace
from lattice_filtration_equations.rational_product_formula import MAX_COMPONENT


def division(*places, t=1, n=0):
    return GaussStep(GaussScale(tuple(PrimePlace(*v) for v in places), t, n))


def raw(step):
    return replace(step, inverse=False)


def smith(matrix):
    diagonal = smith_normal_form(matrix, domain=ZZ)
    return tuple(abs(int(a)) for a in diagonal.diagonal())


def hnf_of_raw(*path):
    h = len(path[0].scale.raw())
    result = eye(h)
    for step in path:
        result = Matrix(step.scale.operator().operator)*result
    return hermite_normal_form(result)


def integral(vector):
    return all(x.denominator == 1 for x in vector)


class GaussDomainTests(unittest.TestCase):
    def test_quartic_correlations_and_isometry(self):
        a, b = division((5, 1)), division((5, 3))
        self.assertEqual(normalization_domain((a,)).smith, normalization_domain((b,)).smith)
        self.assertNotEqual(hnf_of_raw(a), hnf_of_raw(b))
        same, pair = (a, a), (a, b)
        p, q, joint = (certified_domain(*paths)
                       for paths in ((same,), (pair,), (same, pair)))
        self.assertEqual(p.profile.local[0].thresholds, ((1, 6), (3, 2)))
        self.assertEqual(q.profile.local[0].thresholds, ((1, 4), (3, 4)))
        self.assertEqual(joint.profile.local[0].thresholds, ((1, 6), (3, 4)))
        self.assertEqual(p.profile.smith, (1, 1, 5, 5, 5, 5, 25, 25))
        self.assertEqual(q.profile.smith, (5,)*8)
        self.assertEqual(joint.profile.smith, (5,)*6+(25,)*2)
        self.assertEqual(joint.profile.index, 5**10)
        self.assertEqual(joint.inclusion, agreement_domain(same, pair).inclusion)
        self.assertEqual(p.inclusion.source.det_squared, q.inclusion.source.det_squared)
        self.assertNotEqual(p.inclusion.matrix, q.inclusion.matrix)
        for path, model in ((same, p), (pair, q)):
            self.assertEqual(Matrix(model.inclusion.matrix), hnf_of_raw(*path))
            self.assertEqual(model.profile.index, 5**8)
            self.assertTrue(model.inclusion.is_isometric_embedding)
            self.assertEqual(tuple(s.rank for s in model.filtration), (0, 8))
            self.assertEqual(model.filtration[-1].det_squared, model.inclusion.source.det_squared)
            m = Matrix(path[0].scale.operator().then(path[1].scale.operator()).operator)
            h = Matrix(trace_gram(20))
            self.assertEqual(m.T*h*m, 25*h)
        self.assertEqual(a.operator().then(a.operator()).agreement(
            a.operator().then(b.operator())).rank, 0)
        # Independent index check using the sum of the two ideals.
        plus = hermite_normal_form(Matrix.hstack(hnf_of_raw(*same), hnf_of_raw(*pair)))
        self.assertEqual(plus.det()*joint.profile.index, p.profile.index*q.profile.index)

    def test_unbounded_denominator_ratio(self):
        a, b = division((5, 1)), division((5, 3))
        for k in (1, 2, 3, 6, 25):
            p, q = (a, a)*k, (a, b)*k
            first, second = normalization_domain(p), normalization_domain(q)
            self.assertEqual(first.index, 5**(8*k))
            self.assertEqual(second.index, first.index)
            self.assertEqual(second.denominator, 5**k)
            self.assertEqual(first.denominator, 5**((3*k+1)//2))
            self.assertEqual(normalization_domain(p, q).index, 5**(10*k))
        for k in (2, 3):
            p, q = (a, a)*k, (a, b)*k
            self.assertEqual(agreement_domain(p, q).inclusion, certified_domain(p, q).inclusion)

    def test_prime_profiles_against_raw_smith(self):
        # Includes a reduced odd conductor, a cubic character, mixed orders at
        # one prime, base extension at 3 and a zero-size corner.
        for step in (division((3, 1), t=0), division((3, 1), t=3, n=1),
                     division((5, 2), t=2), division((5, 1), (5, 2), t=3),
                     division((7, 2, 5)), division((7, 1), (7, 4), t=2, n=1),
                     division((3, 1), (5, 2)), division((3, 1), (7, 3, 5)),
                     division((11, 5, 3)), division((13, 6), t=3)):
            scale = step.scale
            with self.subTest(scale=scale):
                model = certified_domain((step,))
                diag = model.profile.smith
                self.assertEqual(diag, smith(Matrix(scale.operator().operator)))
                self.assertEqual(Matrix(model.inclusion.matrix), hnf_of_raw(step))
                self.assertEqual(model.profile.denominator, step.operator().cleared().denominator)
                self.assertTrue(all(b % a == 0 for a, b in zip(diag, diag[1:])))
                self.assertTrue(all(a*b == scale.q**scale.exponent
                                    for a, b in zip(diag, reversed(diag))))
                if len(diag) <= 8:
                    if model.profile.index <= MAX_COMPONENT:
                        self.assertEqual(step.operator().integral_source().index, model.profile.index)
                    else:
                        with self.assertRaisesRegex(ValueError, "exceeds toy bound"):
                            step.operator().integral_source()

    def test_prefix_and_endpoint_comparisons(self):
        a = division((3, 1))
        rev = raw(a)
        for path in ((a, rev), (rev, a), (a, a, rev), (rev, rev, a), (a, rev, a)):
            result = certified_domain(path)
            endpoint = certified_domain(path, prefixes=False)
            self.assertEqual(result.profile.index, path[0].operator().integral_source(
                *(step.operator() for step in path[1:])).index)
            basis = Matrix(result.inclusion.matrix).inv()
            final = Matrix(endpoint.inclusion.matrix).inv()
            for v in product(range(9), repeat=2):
                out, all_ok = v, True
                for step in path:
                    out = step.operator().apply(out)
                    all_ok &= integral(out)
                self.assertEqual(integral(basis*Matrix(v)), all_ok)
                self.assertEqual(integral(final*Matrix(v)), integral(out))
        self.assertEqual(normalization_domain((a, rev)).index, 3)
        self.assertEqual(normalization_domain((a, rev), prefixes=False).index, 1)
        self.assertEqual(normalization_domain((rev, a)).index, 1)
        self.assertEqual(agreement_domain((a, rev), ()).profile.index, 1)

    def test_scalar_discrepancy_modulo_three(self):
        # Exhaust the residue box modulo m*d, including a non-unit denominator.
        a = division((3, 1))
        for m in (1, 2, 3):
            model = agreement_domain((a,), (), modulus=m)
            basis_inv = Matrix(model.inclusion.matrix).inv()
            count = 0
            for v in product(range(3*m), repeat=2):
                diff = tuple((x-y)/m for x, y in zip(a.operator().apply(v), v))
                self.assertEqual(integral(diff), integral(basis_inv*Matrix(v)))
                count += integral(diff)
            self.assertEqual(count*model.profile.index, (3*m)**2)

    def test_equal_poles_can_cancel(self):
        a = division((3, 1), (7, 2))
        b = division((3, 1), (7, 2, 3))
        self.assertEqual(a.operator().agreement(b.operator()).rank, 0)
        both = certified_domain((a,), (b,))
        diff = agreement_domain((a,), (b,))
        self.assertEqual(both.profile.index, 21**6)
        self.assertEqual(diff.profile.index, 7**6)
        self.assertEqual(diff.profile.smith, (1,)*6+(7,)*6)
        # z is the single seven-place sum, already in the common order-21 basis.
        seven = division((7, 2))
        z = seven.scale.raw()
        x, y = a.operator().apply(z), b.operator().apply(z)
        self.assertEqual(x[0], Fraction(-1, 3))
        self.assertEqual(y[0], Fraction(2, 3))
        self.assertTrue(integral(tuple(u-v for u, v in zip(x, y))))
        self.assertEqual(Matrix(diff.inclusion.matrix), hnf_of_raw(seven))
        self.assertEqual(Matrix(both.inclusion.matrix), hnf_of_raw(a))
        self.assertEqual(agreement_domain((a,), (a,)).profile.index, 1)

    def test_trace_metric_and_coefficient_counterexample(self):
        for order in (3, 5, 8, 15, 20, 21):
            # Trace of a power of the companion matrix, independently of Mobius.
            phi = cyclotomic_poly(order, polys=True)
            h = phi.degree()
            shift = Matrix(h, h, lambda i, j: -phi.nth(i) if j == h-1 else int(i == j+1))
            self.assertEqual(trace_gram(order)[0], tuple((shift**i).trace() for i in range(h)))
        a = division((3, 1))
        m = Matrix(a.scale.operator().operator)
        self.assertEqual(m, Matrix([[1, -2], [2, -1]]))
        self.assertEqual(m.T*m, Matrix([[5, -4], [-4, 5]]))
        h = Matrix(trace_gram(3))
        self.assertEqual(m.T*h*m, 3*h)
        self.assertEqual(tuple(s.rank for s in canonical_filtration(((6,-3),(-3,6)))), (0, 2))
        self.assertEqual(canonical_filtration(((5,-4),(-4,5)))[1].basis, ((1, 1),))
        model = certified_domain((a,))
        g = tuple(tuple(int(x) for x in row) for row in model.inclusion.source.gram)
        self.assertEqual(model.filtration, canonical_filtration(g))

    def test_cross_prime_embeddings_and_large_rank_profile(self):
        a = division((7, 2))
        b = division((3, 1), (7, 3))
        self.assertEqual(a.scale.order, b.scale.order)
        both = certified_domain((a, raw(b)), (b, raw(a)))
        self.assertEqual(both.profile.local[1].character_order, 6)
        # Prime 3 divides the other character order to the second power.
        x = division((3, 1), (19, 2), t=15, n=3)
        profile = normalization_domain((x,))
        self.assertEqual(len(profile.smith), 108)
        self.assertEqual(profile.index, 57**(315*54))
        self.assertTrue(all(i*j == 57**315 for i, j in zip(profile.smith, reversed(profile.smith))))
        with self.assertRaises(ValueError):
            certified_domain((x,))

    def test_bad_selectors_bases_and_budgets(self):
        a, b = division((3, 1)), division((5, 1))
        for args in ((), ((),), ((a, b),), ((a,), (b,)), ((a.scale,),)):
            with self.assertRaises(ValueError):
                normalization_domain(*args)
        for value in (0, -1, True, 1.0, Fraction(1)):
            with self.assertRaises(ValueError):
                agreement_domain((a,), (), modulus=value)
            with self.assertRaises(ValueError):
                trace_gram(value)
            with self.assertRaises(ValueError):
                certified_domain((a,), max_rank=value)
        with self.assertRaises(ValueError):
            normalization_domain((a,), prefixes=1)
        with self.assertRaises(ValueError):
            normalization_domain((GaussStep(replace(a.scale, max_order=2)),))
        with self.assertRaises(ValueError):
            GaussStep(a.scale, inverse=1)
        with self.assertRaises(ValueError):
            GaussStep(3)
        with self.assertRaises(ValueError):
            agreement_domain((a,), (b,))


if __name__ == "__main__":
    unittest.main()
