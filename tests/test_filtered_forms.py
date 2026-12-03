from fractions import Fraction
import unittest

from lattice_filtration_equations.filtered_forms import (
    integral_extension, joint_diagonal_moments,
)


class FilteredFormsTests(unittest.TestCase):
    def test_same_support_changed_weights_break_joint_moments(self):
        target = ((1,), (Fraction(1, 2),) * 2, (Fraction(1, 2),) * 2)
        good = joint_diagonal_moments()
        wrong = joint_diagonal_moments(Fraction(3, 4))
        self.assertEqual(good, target)
        self.assertEqual(tuple(tuple(bool(x) for x in row) for row in good),
                         tuple(tuple(bool(x) for x in row) for row in wrong))
        self.assertNotEqual(wrong[1], target[1])
        self.assertNotEqual(wrong[2], target[2])

    def test_one_sided_retraction_fails_symmetry_and_doubling(self):
        x, swapped = (2, 1, 3, 0), (2, 3, 1, 0)
        self.assertEqual(integral_extension(x), integral_extension(swapped))
        self.assertNotEqual(integral_extension(x, symmetrize=False),
                            integral_extension(swapped, symmetrize=False))
        self.assertEqual(integral_extension((2, 0, 0, 0)), 4)
        self.assertEqual(integral_extension((0, 1, 0, 0)), 1)
