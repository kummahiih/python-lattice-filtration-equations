import unittest
from dataclasses import replace
from fractions import Fraction as F

from lattice_filtration_equations.rational_height import (
    height_certificate, multiplicative_height,
)
from lattice_filtration_equations.rational_product_formula import MAX_COMPONENT


class RationalHeightTests(unittest.TestCase):
    def test_local_height_and_denominator(self):
        c = height_certificate(F(12, 35))
        self.assertEqual(c.real_factor, 1)
        self.assertEqual(c.finite_factors, ((2, F(1)), (3, F(1)),
                                           (5, F(5)), (7, F(7))))
        self.assertEqual((c.denominator, c.local_product, c.height), (35, 35, 35))
        self.assertTrue(c.verify())
        inverse = height_certificate(F(35, 12))
        self.assertEqual(inverse.real_factor, F(35, 12))
        self.assertEqual(inverse.denominator, 12)
        self.assertEqual(inverse.height, 35)
        self.assertTrue(inverse.verify())

    def test_sign_units_and_zero(self):
        for q in (0, F(0), 1, -1):
            self.assertEqual(multiplicative_height(q), 1)
        for q in (F(12, 35), F(35, 12), F(7), F(1, 7)):
            self.assertEqual(multiplicative_height(-q), multiplicative_height(q))
            self.assertEqual(multiplicative_height(1/q), multiplicative_height(q))
        with self.assertRaises(ValueError):
            height_certificate(0)

    def test_multiplication_and_powers(self):
        H = multiplicative_height
        a, b = F(2, 3), F(3, 2)
        self.assertEqual((H(a*b), H(a)*H(b)), (1, 9))
        self.assertEqual(H(F(2, 3)*F(5, 7)), H(F(2, 3))*H(F(5, 7)))
        for q in (F(2, 3), F(-7, 2), F(1)):
            for n in range(-4, 5):
                self.assertEqual(H(q**n), H(q)**abs(n))
        grid = [F(a, b) for a in range(-6, 7) for b in range(1, 7)]
        for a in grid:
            for b in grid:
                self.assertLessEqual(H(a*b), H(a)*H(b))

    def test_height_is_not_length_or_denominator(self):
        self.assertEqual(multiplicative_height(F(1, 100)), 100)
        self.assertEqual(multiplicative_height(F(100, 1)), 100)
        self.assertEqual(height_certificate(F(100, 1)).denominator, 1)

    def test_forged_certificate(self):
        c = height_certificate(F(12, 35))
        self.assertFalse(replace(c, height=12).verify())
        self.assertFalse(replace(c, height=True).verify())
        self.assertFalse(replace(c, ledger=replace(
            c.ledger, valuations=c.ledger.valuations[:-1])).verify())
        self.assertFalse(replace(c, ledger=None).verify())

    def test_small_grid_against_minimal_denominator(self):
        for a in range(-12, 13):
            for b in range(1, 13):
                if not a:
                    continue
                q = F(a, b)
                c = height_certificate(q)
                d = next(k for k in range(1, b+1) if (k*q).denominator == 1)
                self.assertEqual(c.denominator, d)
                self.assertEqual(c.height, max(abs(int(d*q)), d))
                self.assertTrue(c.verify())

    def test_exact_input_and_separate_certificate_bound(self):
        for q in (True, 0.5, "12/35"):
            with self.assertRaises(ValueError):
                multiplicative_height(q)
            with self.assertRaises(ValueError):
                height_certificate(q)
        self.assertEqual(multiplicative_height(MAX_COMPONENT+1), MAX_COMPONENT+1)
        with self.assertRaises(ValueError):
            height_certificate(MAX_COMPONENT+1)


if __name__ == "__main__":
    unittest.main()
