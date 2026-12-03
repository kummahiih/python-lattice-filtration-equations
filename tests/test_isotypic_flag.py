import unittest

from lattice_filtration_equations.isotypic_flag import (
    opposite_exponent_contributions, strictly_below,
)


class IsotypicFlagTests(unittest.TestCase):
    def test_strict_dominance_but_not_a_total_order(self):
        self.assertTrue(strictly_below((3, 1), (4, 0)))
        self.assertFalse(strictly_below((4, 1, 1), (3, 3, 0)))
        self.assertFalse(strictly_below((3, 3, 0), (4, 1, 1)))
        self.assertFalse(strictly_below((3, 3, 0), (3, 3, 0)))
        with self.assertRaises(ValueError):
            strictly_below((3, 1), (3, 2))

    def test_both_contracted_supports_force_zero_pairing(self):
        self.assertEqual(opposite_exponent_contributions((1, 2), (1, 2)), ())
        self.assertEqual(opposite_exponent_contributions((-2, 1), (2, 3)), ((-2, 2),))
        self.assertEqual(opposite_exponent_contributions((0, 1), (0, 2)), ((0, 0),))
