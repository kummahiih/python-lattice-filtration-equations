"""CCXXIII. Check certificates directly in the interval of cutoffs."""
from math import isqrt
import unittest

from lattice_filtration_equations.diameter_row import diameter_row
from lattice_filtration_equations.tied_roots import pair


class DiameterRowTests(unittest.TestCase):
    def check_interval(self, x, d):
        j = diameter_row(x, d)
        self.assertTrue(j >= 5 and j % 2)
        # One even quotient on the endpoints forces it on the interval.
        h = x//(2*j)
        self.assertGreater(h, 0)
        self.assertLessEqual(2*h*j, x)
        self.assertLess(x+d, (2*h+1)*j)
        return j

    def test_examples(self):
        for x, d, expected in ((1024, 160, 511),
                               (174097, 54, 837),
                               (385922344802, 802, 58479),
                               (2**64+2, 1000, 1320693)):
            j = self.check_interval(x, d)
            self.assertEqual(j, expected)
            self.assertEqual({z//j for z in range(x, x+d+1)}, {x//j})
        j = diameter_row(174097, 54)
        readings = [pair(j, x) for x in (174097, 174151)]
        self.assertTrue(all(u == v for u, v in readings))
        self.assertNotEqual(*readings)

    def test_switches_and_large_integers(self):
        # Equality at 4*K^2 = x and J^3 = x for small diameters.
        for center in (256**3, 20**12, 10**120, 10**420):
            for x in range(center-1, center+2):
                for d in (0, 1, isqrt(isqrt(x)), isqrt(x), 5*isqrt(x)):
                    self.check_interval(x, d)
        for t in (20, 50, 100):
            x = t**12
            for d in (0, t**4//4-1, t**4//4):
                j = self.check_interval(x, d)
                if 4*d+1 <= t**4:
                    self.assertLessEqual(j, 2*max(4*d+1, 20*t**3))
                else:
                    self.assertLessEqual(j, 16*t**4)

    def test_small_intervals_and_bad_arguments(self):
        for x in range(1024, 1124):
            for d in range(5*isqrt(x)+1):
                self.check_interval(x, d)
        for x, d in ((1023, 0), (1024, 161), (1024, -1), (1024, True),
                     (1024.0, 0), (1024, 1.0)):
            with self.assertRaises(ValueError):
                diameter_row(x, d)
