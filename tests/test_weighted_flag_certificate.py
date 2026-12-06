from fractions import Fraction as Q
import unittest

from lattice_filtration_equations.weighted_flag_certificate import (
    common_basis_pairing, convex_support_certificate, tends_to_zero,
)


class WeightCertificateTests(unittest.TestCase):
    def test_support_is_not_the_least_norm_certificate(self):
        support = ((4, 0, 0), (1, 3, 0), (1, 2, 1))
        value = convex_support_certificate(support, (Q(1, 7), 0, Q(6, 7)))
        self.assertEqual(value, ((Q(10, 7), Q(12, 7), Q(6, 7)),
                                 Q(40, 7), (Q(40, 7), Q(46, 7), Q(40, 7)), True))
        self.assertFalse(convex_support_certificate(support, (Q(1, 3),) * 3)[-1])

    def test_zero_exponent_is_not_decay(self):
        self.assertFalse(tends_to_zero(((1, 0), (0, 1)), (1, 0)))
        self.assertTrue(tends_to_zero(((1, 0), (0, 1)), (1, 1)))

    def test_equal_sorted_spectra_do_not_fix_the_pairing(self):
        left, right = (2, 1), (1, 2)
        self.assertEqual(sorted(left), sorted(right))
        self.assertEqual(common_basis_pairing(left, right), 4)
        self.assertEqual(common_basis_pairing(left, left), 5)

    def test_reject_inexact_inputs_to_low_level_api(self):
        for bad in (True, 1.0, "1"):
            with self.assertRaises(ValueError):
                convex_support_certificate(((1, 0), (0, 1)), (bad, 0))
            with self.assertRaises(ValueError):
                convex_support_certificate(((bad, 0),), (1,))
            with self.assertRaises(ValueError):
                common_basis_pairing((bad,), (1,))
            with self.assertRaises(ValueError):
                tends_to_zero(((1,),), (bad,))
        self.assertEqual(common_basis_pairing((Q(1, 2),), (2,)), 1)
