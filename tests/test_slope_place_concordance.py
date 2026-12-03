import unittest
from fractions import Fraction as F

from lattice_filtration_equations.slope_place_concordance import mixed_place_example, place_factors


class PlaceConcordanceTests(unittest.TestCase):
    def test_exact_mixed_place_ledger(self):
        c = mixed_place_example()
        self.assertEqual((c.field_degree, c.ambient, c.kernel, c.quotient), (3, 800, 64, F(25, 2)))
        self.assertEqual(c.ambient, c.kernel*c.quotient)
        self.assertEqual((c.wrong_ambient, c.wrong_quotient), (160, 27))

    def test_single_place_and_fractional_norm(self):
        self.assertEqual(place_factors((9,), (1,)), 9)
        self.assertEqual(place_factors((9,), (2,), F(1, 3)), 9)

    def test_place_domain(self):
        for d, w in (((1,), (0,)), ((1, 2), (1,)), ((-1,), (1,)), ((1.0,), (1,))):
            with self.assertRaises(ValueError):
                place_factors(d, w)
