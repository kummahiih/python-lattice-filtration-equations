"""Fixed-width components in otherwise ordinary fractions must not change counts."""
from fractions import Fraction
import unittest

from lattice_filtration_equations.probability_root import jump_filter
from lattice_filtration_equations.root_tower import window_weights
from lattice_filtration_equations.word_origins import report_filter


class Byte(int):
    """Model signed eight-bit multiplication without an extra dependency."""

    def __mul__(self, other):
        return Byte((int(self) * int(other) + 128) % 256 - 128)

    __rmul__ = __mul__


class SmallRatio(Fraction):
    @property
    def numerator(self):
        return Byte(super().numerator)

    @property
    def denominator(self):
        return Byte(super().denominator)


def bounded(n, d=1):
    # Fraction copies the components supplied by another Rational.
    return Fraction(SmallRatio(n, d))


class FractionComponentTests(unittest.TestCase):
    def test_report_total_and_first_line(self):
        def read(p):
            return report_filter(4, 24, ((p, 0), (0, Fraction(1, 4))))

        result = read(bounded(3, 4))
        self.assertEqual(sum(map(sum, result.gram)), 384)
        self.assertEqual(result.gram, ((288, 0), (0, 96)))
        self.assertEqual(result.stages[1].basis, ((0, 1),))
        self.assertEqual(result.stages, read(Fraction(3, 4)).stages)

    def test_jump_support_and_stages(self):
        expected = jump_filter(34, 2)
        result = jump_filter(34, bounded(2))
        self.assertEqual(result.gram, ((28, -12), (-12, 28)))
        self.assertTrue({(65, 65), (67, 67)} <= result.odd)
        self.assertEqual((result.odd, result.even), (expected.odd, expected.even))
        self.assertEqual(result.stages, expected.stages)
        self.assertEqual(result.saturated_stages, expected.saturated_stages)

    def test_window_denominator_and_inclusive_boundary(self):
        # 65 / (5/2) is 26. The first eligible odd label is 27.
        expected = jump_filter(65, Fraction(5, 2))
        self.assertEqual(window_weights(65, bounded(5, 2), 1),
                         (len(expected.odd), len(expected.even)))
        self.assertIn((17, 51), jump_filter(34, bounded(2)).odd)
        with self.assertRaises(ValueError):
            jump_filter(65, bounded(127, 64))
