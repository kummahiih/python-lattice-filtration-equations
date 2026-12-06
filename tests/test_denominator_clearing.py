import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.denominator_clearing import (
    diagonal_clearing, local_correction,
)


class DenominatorClearingTests(unittest.TestCase):
    def test_one_denominator(self):
        c = diagonal_clearing((F(1, 2), 1))
        self.assertEqual(c.global_correction, ((2, 0), (0, 1)))
        self.assertEqual(c.coefficient_index, 2)
        self.assertEqual(c.prime_losses, ((2, 1),))
        self.assertEqual(c.minimal_local(2).corrected, ((1, 0), (0, 1)))
        self.assertEqual(c.minimal_local(3).loss, 0)
        self.assertTrue(c.verify())

    def test_separate_primes_and_permutation(self):
        c = diagonal_clearing((F(1, 2), F(1, 3)))
        self.assertEqual(c.coefficient_index, 6)
        self.assertEqual(c.prime_losses, ((2, 1), (3, 1)))
        self.assertEqual(c.minimal_local(2).correction, ((2, 0), (0, 1)))
        self.assertEqual(c.minimal_local(3).correction, ((1, 0), (0, 3)))
        self.assertEqual(c.minimal_local(5).loss, 0)
        r = diagonal_clearing(tuple(reversed(c.intersection.scales)))
        self.assertEqual((r.coefficient_index, r.prime_losses),
                         (c.coefficient_index, c.prime_losses))
        # Permute the actual family columns and the correction rows.
        w = c.minimal_local(2)
        y = tuple(tuple(reversed(row)) for row in w.family)
        u = tuple(reversed(w.correction))
        self.assertEqual(local_correction(y, u, 2).loss, w.loss)

    def test_local_upper_bound_not_minimum(self):
        c = diagonal_clearing((F(1, 2), 1))
        w = local_correction(c.family, ((4, 0), (0, 1)), 2)
        self.assertTrue(w.verify())
        self.assertEqual(w.loss, 2)
        self.assertEqual(c.minimal_local(2).loss, 1)
        # 1/3 is a unit at 2; local integrality is not global integrality.
        w = local_correction(c.family, ((2, 0), (0, F(1, 3))), 2)
        self.assertEqual(w.loss, 1)
        self.assertEqual(w.corrected[1][1], F(1, 3))
        self.assertTrue(w.verify())

    def test_non_diagonal_supplied_witness(self):
        y = ((F(1, 2), F(1, 2)), (0, 1))
        w = local_correction(y, ((1, 0), (1, 2)), 2)
        self.assertEqual(w.corrected, ((1, 1), (1, 2)))
        self.assertEqual(w.loss, 1)
        self.assertTrue(w.verify())

    def test_invalid_witnesses(self):
        y = ((F(1, 2), 0), (0, 1))
        for u in (((1, 0), (0, 1)), ((0, 0), (0, 1)),
                  ((2, 0), (0, F(1, 2))), ((2, 0),), ((2, 0), (0, 1.0))):
            with self.subTest(u=u):
                with self.assertRaises(ValueError):
                    local_correction(y, u, 2)
        for p in (0, 1, 4, True, 2.0):
            with self.subTest(p=p):
                with self.assertRaises(ValueError):
                    local_correction(y, ((2, 0), (0, 1)), p)
        w = local_correction(y, ((2, 0), (0, 1)), 2)
        self.assertFalse(replace(w, loss=0).verify())
        self.assertFalse(replace(w, corrected=((0, 0), (0, 1))).verify())

    def test_diagonal_minimum_by_independent_residue_count(self):
        for a, b in product((1, 2, 3, 4), repeat=2):
            c = diagonal_clearing((F(1, a), F(1, b)))
            for p in (2, 3):
                # Modulus 36 contains each denominator's p-primary part.
                # Use p**2 here (the maximum p-exponent of our denominators).
                modulus = p**2
                good = sum((F(x, a).denominator % p != 0
                            and F(y, b).denominator % p != 0)
                           for x, y in product(range(modulus), repeat=2))
                self.assertEqual(modulus**2 // good, p**c.minimal_local(p).loss)


if __name__ == "__main__":
    unittest.main()
