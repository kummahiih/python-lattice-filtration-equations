"""Independent finite checks for the two shift ranges in chapter CXC."""
from itertools import product
import unittest

from lattice_filtration_equations.sieve_periods import failed_moments
from lattice_filtration_equations.sieve_radius import (
    construction, lag_one, minimum_periods,
)


class RadiusTests(unittest.TestCase):
    def test_supports_and_moments(self):
        for b in range(3):
            for a in (1, 4, 5, 14):
                n, u, v = construction(a, b)
                self.assertEqual(n, (60 if a < 5 else 90)*(2*b+1))
                self.assertEqual(set(u), {x for x in range(n) if x % 6 == 3})
                self.assertEqual(set(v), {x for x in range(n)
                                          if x % 5 == 0 and x % 2 and x % 3})
                self.assertEqual(failed_moments(n, u, v, position=a, phase=b), ())
                self.assertEqual({len(y) for y in [*u.values(), *v.values()]}, {1})

    def test_failure_after_endpoints(self):
        for a in (4, 14):
            n, u, v = construction(a, 1)
            bad = failed_moments(n, u, v, position=a+1)
            self.assertIn((1, 1, 10, 0) if a == 4 else (0, 0, 30, 0), bad)
        # Equality of the two normalized diagonal overlaps fails at lag 30.
        # The two V factors are the distinct primitive cube roots, averaging -1/2.
        self.assertEqual({(v[(x+30) % n][0]-v[x][0]) % n for x in v},
                         {n//3, 2*n//3})
        self.assertTrue(all(u[x] == u[(x+30) % n] for x in u))

    def test_integer_rows(self):
        for row in ((-3, 2, 2, 2, 2), (1, 1, -1, -2, 2)):
            self.assertEqual(lag_one(row), 0)
            self.assertFalse(failed_moments(*construction(4, 1, row=row), position=4))
        for row in product((-2, -1, 1, 2), repeat=5):
            if sum(x*x for x in row) < 11:
                self.assertNotEqual(lag_one(row), 0)
        bad = failed_moments(*construction(4, 1, row=(1,)*5), position=4)
        self.assertIn((0, 0, 6, 0), bad)

    def test_invalid(self):
        for a, b in ((0, 0), (15, 1), (2, -1), (True, 1), (1, 0.1)):
            with self.assertRaises(ValueError):
                minimum_periods(a, b)
        for row in ((1, 2), (1, 2, 3, 4, 0), (1, 2, 3, 4, 5.0)):
            with self.assertRaises(ValueError):
                construction(4, 1, row=row)
        with self.assertRaises(ValueError):
            failed_moments(*construction(1, 1), phase=-1)
