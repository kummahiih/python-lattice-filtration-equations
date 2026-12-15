from dataclasses import replace
from itertools import product
import unittest

from sympy import Matrix, Symbol, ZZ, cyclotomic_poly, rem
from sympy.matrices.normalforms import smith_normal_form

from lattice_filtration_equations.gauss_domains import (
    GaussStep, agreement_domain, certified_domain, normalization_domain,
)
from lattice_filtration_equations.matrix_gauss import (
    GaussScale, NinePlace, PrimePlace, direct_corner,
)
from lattice_filtration_equations.nine_fourier import direct_nine_corner, frequency_classes


def scale(k, t=1, n=0, frequency=(1, 0)):
    return GaussScale((NinePlace(k, frequency),), t, n)


def split_counts():
    # Build fiber sizes without logs, generators or additive characters.
    rows = []
    for s, r in product(range(3), repeat=2):
        pairs = [(x, y) for x, y in product(range(3), repeat=2)
                 if (x+y) % 3 == s and x*y % 3 == r]
        field = [(x, y) for x, y in product(range(3), repeat=2)
                 if 2*x % 3 == s and (x*x+y*y) % 3 == r]
        rows.append((len(pairs), len(field)))
    return rows


class NineFourierTests(unittest.TestCase):
    def test_all_ranks_through_two_and_frequencies(self):
        for k in range(1, 8):
            for coord in product(range(3), repeat=2):
                if coord == (0, 0):
                    continue
                place = NinePlace(k, coord)
                with self.subTest(place=place):
                    for t in (0, 1, 2):
                        expected = direct_nine_corner(place, t)
                        self.assertEqual(scale(k, t, frequency=coord).corner(), expected)

    def test_closed_phases_and_descent(self):
        z = Symbol("z")
        phi = cyclotomic_poly(24, z)
        omega = z**8
        s = z**3+z**9
        self.assertEqual(rem(s**2+2, phi, z), 0)
        for k in range(1, 8):
            obj = scale(k)
            self.assertEqual(NinePlace(k).descends_by_norm, k == 4)
            self.assertEqual(obj.q, 9)
            # Compare every result after explicit embedding in order 24.
            embedded = sum(c*z**(j*(24//obj.order)) for j, c in enumerate(obj.raw()))
            if k % 2:
                expected = (omega**2-omega)*(1+s if k in (1, 3) else 1-s)
            else:
                expected = 3 if k == 4 else -3
            self.assertEqual(rem(embedded-expected, phi, z), 0)
        self.assertEqual(scale(4).order, 3)
        self.assertEqual(scale(2).order, 12)
        self.assertEqual(scale(1).order, 24)
        with self.assertRaises(ValueError):
            scale(4).operator().agreement(scale(2).operator())

    def test_lift_vs_split_and_frequency_sign(self):
        self.assertEqual(split_counts(), [(1,1), (0,2), (2,0), (2,0), (1,1),
                                          (0,2), (2,0), (1,1), (0,2)])
        prime = PrimePlace(3, 1)
        for t in (0, 1, 2, 3, 15):
            split = GaussScale((prime, prime), t, 3)
            field = scale(4, t, 3)
            self.assertEqual(field.raw(), tuple((-1)**t*x for x in split.raw()))
            self.assertEqual(field.operator().agreement(split.operator()).rank,
                             0 if t % 2 else 2)
            self.assertEqual(normalization_domain((GaussStep(split),)).smith,
                             normalization_domain((GaussStep(field),)).smith)
        # 1+i has norm -1. This additive frequency does not descend
        # through the trace with a scalar from the base field.
        self.assertEqual(scale(4, frequency=(1, 1)).corner(), (-3, 0))

    def test_frobenius_fibers_and_changed_frequency(self):
        self.assertEqual(scale(1).raw(), scale(3).raw())
        self.assertEqual(scale(5).raw(), scale(7).raw())
        self.assertNotEqual(scale(1).raw(), scale(5).raw())
        for t in range(1, 6):
            a, b = (scale(k, t, frequency=(1, 1)) for k in (1, 3))
            self.assertEqual(a.operator().agreement(b.operator()).rank, 8 if t == 4 else 0)
            # Frobenius also acts on the additive frequency.
            self.assertEqual(a.raw(), scale(3, t, frequency=(1, 2)).raw())
            self.assertEqual(normalization_domain((GaussStep(a),)),
                             normalization_domain((GaussStep(b),)))

    def test_digit_weights_against_smith(self):
        for k in range(1, 8):
            obj = scale(k)
            result = certified_domain((GaussStep(obj),))
            table = result.profile.local[0].thresholds
            for u, weight in table:
                r = (-u*k) % 8
                self.assertEqual(weight, r//3 + r%3)
                self.assertEqual(weight % 2, k % 2)
            expected = (1, 1, 3, 3, 3, 3, 9, 9) if k % 2 else (3,)*len(obj.raw())
            self.assertEqual(result.profile.smith, expected)
            self.assertEqual(result.profile.index, 3**len(obj.raw()))
            self.assertEqual(obj.operator(inverse=True).integral_source().index,
                             result.profile.index)
        self.assertEqual(normalization_domain((GaussStep(scale(1)),)).local[0].thresholds,
                         ((1, 3), (3, 3), (5, 1), (7, 1)))
        self.assertEqual(normalization_domain((GaussStep(scale(4)),)).local[0].thresholds,
                         ((1, 2),))

    def test_common_embeddings_for_mixed_products(self):
        for places in ((NinePlace(1), PrimePlace(3, 1)), (NinePlace(3), NinePlace(5)),
                       (NinePlace(2), NinePlace(1)), (NinePlace(4), PrimePlace(5, 2)),
                       (NinePlace(4), NinePlace(4)), (NinePlace(7), NinePlace(1), NinePlace(4))):
            obj = GaussScale(places, 2, 1)
            with self.subTest(places=places):
                d = smith_normal_form(Matrix(obj.operator().operator), domain=ZZ)
                profile = certified_domain((GaussStep(obj),)).profile
                self.assertEqual(profile.smith, tuple(abs(int(a)) for a in d.diagonal()))
                self.assertEqual(profile.index, obj.q**(obj.exponent*len(profile.smith)//2))
        a, b = GaussStep(scale(1)), GaussStep(scale(5))
        self.assertEqual(GaussScale((NinePlace(1), NinePlace(5)), 1).raw(), (-9,)+(0,)*7)
        self.assertEqual(normalization_domain((a, a)).denominator, 27)
        self.assertEqual(normalization_domain((a, b)).denominator, 9)
        self.assertEqual(normalization_domain((a, a), (a, b)).index, 3**20)
        self.assertEqual(agreement_domain((a, a), (a, b)).inclusion,
                         certified_domain((a, a), (a, b)).inclusion)

    def test_scalar_vs_diagonal_frequency(self):
        self.assertEqual(frequency_classes(2), ((1, 5), (2, 6), (3, 7), (4,)))
        for t in (1, 2, 3, 4, 8, 15, 45):
            self.assertEqual(len(frequency_classes(t, scalar=False)), 7)
            self.assertEqual(len(frequency_classes(t)) == 7, t % 2 == 1)
        for k in range(1, 8):
            v = NinePlace(k)
            self.assertEqual(direct_nine_corner(v, 2, first=(0, 0)), (0,)*len(scale(k).raw()))
            # Compare the direct two-row response to the determinant rule,
            # expressed in a single ambient order-24 basis.
            z = Symbol("z")
            phi = cyclotomic_poly(24, z)
            obj = scale(k, 2)
            def embed(coeffs):
                return sum(c*z**(j*(24//obj.order)) for j, c in enumerate(coeffs))
            response = embed(direct_nine_corner(v, 2, first=(1, 1)))
            twist = z**((-3*k) % 24)
            self.assertEqual(rem(response-twist*embed(obj.corner()), phi, z), 0)
        for coord in product(range(3), repeat=2):
            if coord != (0, 0):
                self.assertEqual(scale(2, 2, frequency=coord).raw(),
                                 scale(6, 2, frequency=coord).raw())
        self.assertNotEqual(direct_nine_corner(NinePlace(2), 2, first=(1, 1)),
                            direct_nine_corner(NinePlace(6), 2, first=(1, 1)))

    def test_reject_invalid_data(self):
        for k in (True, 0, 8, 1.0, -1):
            with self.assertRaises(ValueError):
                NinePlace(k)
        for freq in ((0, 0), (0, 3), (-1, 1), (False, 1), (1.0, 0), (1,), 1, [1, 1]):
            with self.assertRaises(ValueError):
                NinePlace(2, freq)
        for t in (True, 3, -1, 1.0):
            with self.assertRaises(ValueError):
                direct_nine_corner(NinePlace(1), t)
        with self.assertRaises(ValueError):
            direct_nine_corner(PrimePlace(3, 1), 1)
        with self.assertRaises(ValueError):
            direct_corner(NinePlace(4), 1)
        with self.assertRaises(ValueError):
            direct_nine_corner(NinePlace(2), 0, first=(0, 0))
        with self.assertRaises(ValueError):
            direct_nine_corner(NinePlace(2), 1, first=(1, True))
        with self.assertRaises(ValueError):
            frequency_classes(0)
        with self.assertRaises(ValueError):
            frequency_classes(2, scalar=1)
        with self.assertRaises(ValueError):
            replace(scale(1), max_order=23).raw()


if __name__ == "__main__":
    unittest.main()
