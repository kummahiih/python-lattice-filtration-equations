from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import unittest

from lattice_filtration_equations.pieri_norms import dimension, pieri_factor, pieri_product


class PieriNormTests(unittest.TestCase):
    def test_pieri_orientation_picks_the_earlier_missing_row(self):
        self.assertEqual(pieri_factor((0, 0), (1,)), 1)
        self.assertEqual(pieri_factor((1, 0), (2,)), 2)
        with self.assertRaises(ValueError):
            pieri_factor((0, 0), (2,))

    def test_complement_trace_ratio(self):
        cases = 0
        for n in range(1, 5):
            for shape in combinations_with_replacement(range(4), n):
                shape = shape[::-1]
                for c in range(n + 1):
                    for strip in combinations(range(1, n + 1), c):
                        out = tuple(x + (a in strip) for a, x in enumerate(shape, 1))
                        if out != tuple(sorted(out, reverse=True)):
                            continue
                        other = tuple(a for a in range(1, n + 1) if a not in strip)
                        self.assertEqual(
                            1 / pieri_factor(shape, strip),
                            dimension(out) / dimension(shape) / pieri_factor(out, other),
                        )
                        cases += 1
        self.assertGreater(cases, 100)

    def test_ordered_telescoping_and_same_column_reverse_control(self):
        mu = (2, 1, 0)
        self.assertEqual(pieri_product(mu, ((3,), (2, 3))), (Fraction(8), 16))
        with self.assertRaises(ValueError):
            pieri_product(mu, ((2, 3), (3,)))
