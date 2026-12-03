import unittest
from fractions import Fraction as F

from lattice_filtration_equations.gaussian_mass import comparisons, mass_interval, shell_counts


class GaussianMassTests(unittest.TestCase):
    def test_graph_multiplicities(self):
        self.assertEqual(shell_counts(4), (1, 2, 2, 2))
        self.assertEqual(shell_counts(4, half_shift=True), (2, 2, 2, 2))
        self.assertEqual(shell_counts(4, duplicate_origin=True), (2, 2, 2, 2))
        self.assertEqual(shell_counts(1), (1,))

    def test_rational_intervals(self):
        self.assertEqual(mass_interval(F(1, 2), 1), (F(1), F(15, 7)))
        self.assertEqual(mass_interval(F(1, 2), 1, True),
                         (F(1), 1 + F(2, 2**9) / (1 - F(1, 2**16))))
        for shifted in (False, True):
            lo, hi = mass_interval(F(1, 2), 2, shifted)
            fine_lo, fine_hi = mass_interval(F(1, 2), 4, shifted)
            self.assertLess(lo, fine_lo)
            self.assertLess(fine_hi, hi)
        with self.assertRaises(ValueError):
            mass_interval(0.5)

    def test_full_mass_strict_comparisons(self):
        self.assertEqual(comparisons(), (True, True, True, True))
