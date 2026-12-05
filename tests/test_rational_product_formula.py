import unittest
from dataclasses import replace
from fractions import Fraction as F

from lattice_filtration_equations.rational_product_formula import (
    MAX_COMPONENT, product_formula,
)


class RationalProductFormulaTests(unittest.TestCase):
    def test_worked_example(self):
        c = product_formula(F(12, 35))
        self.assertEqual(c.valuations, ((2, 2), (3, 1), (5, -1), (7, -1)))
        self.assertEqual(c.finite_factors, ((2, F(1, 4)), (3, F(1, 3)),
                                           (5, F(5)), (7, F(7))))
        self.assertEqual(c.real_factor, F(12, 35))
        self.assertEqual(c.finite_product, F(35, 12))
        self.assertEqual(c.total, F(1))
        self.assertTrue(c.verify())

    def test_sign_units_and_reciprocal(self):
        positive = product_formula(F(12, 35))
        negative = product_formula(F(-12, 35))
        self.assertEqual(positive.valuations, negative.valuations)
        self.assertEqual(positive.real_factor, negative.real_factor)
        inverse = product_formula(F(35, 12))
        self.assertEqual(inverse.valuations, tuple((p, -e) for p, e in positive.valuations))
        for value in (1, -1):
            c = product_formula(value)
            self.assertEqual(c.valuations, ())
            self.assertEqual(c.finite_product, F(1))
            self.assertTrue(c.verify())

    def test_multiplication_and_cancellation(self):
        a, b = product_formula(F(12, 35)), product_formula(F(35, 18))
        result = product_formula(a.value * b.value)
        left, right = dict(a.valuations), dict(b.valuations)
        expected = tuple((p, left.get(p, 0) + right.get(p, 0))
                         for p in sorted(left.keys() | right.keys())
                         if left.get(p, 0) + right.get(p, 0))
        self.assertEqual(result.valuations, expected)
        self.assertEqual(result.valuations, ((2, 1), (3, -1)))
        self.assertEqual(result.finite_product, a.finite_product * b.finite_product)

    def test_reject_incomplete_or_forged_certificate(self):
        c = product_formula(F(12, 35))
        for valuations in (c.valuations[:-1], ((12, 1), (35, -1)),
                           ((2, 2), (3, 1), (5, -1), (7, 1)),
                           c.valuations + ((7, -1),),
                           ((2, 0),) + c.valuations, tuple(reversed(c.valuations))):
            with self.subTest(valuations=valuations):
                self.assertFalse(replace(c, valuations=valuations).verify())

    def test_input_domain_and_bound(self):
        for value in (0, F(0), True, 0.5, "12/35", MAX_COMPONENT + 1,
                      F(1, MAX_COMPONENT + 1)):
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    product_formula(value)
        self.assertTrue(product_formula(MAX_COMPONENT).verify())
        self.assertTrue(product_formula(F(1, MAX_COMPONENT)).verify())

    def test_small_grid_against_independent_repeated_division(self):
        for a in range(-20, 21):
            for b in range(1, 21):
                if a == 0:
                    continue
                q = F(a, b)
                c = product_formula(q)
                expected = []
                for p in (2, 3, 5, 7, 11, 13, 17, 19):
                    n, d = abs(q.numerator), q.denominator
                    e = 0
                    while n % p == 0:
                        n //= p
                        e += 1
                    while d % p == 0:
                        d //= p
                        e -= 1
                    if e:
                        expected.append((p, e))
                self.assertEqual(c.valuations, tuple(expected))
                self.assertEqual(c.total, F(1))


if __name__ == "__main__":
    unittest.main()
