import unittest
from fractions import Fraction
from itertools import product
from lattice_filtration_equations import canonical_filtration


class FiltrationTests(unittest.TestCase):
    def test_diagonal_order_and_equal_slope(self):
        stages = canonical_filtration([[9, 0, 0, 0], [0, 1, 0, 0],
                                       [0, 0, 4, 0], [0, 0, 0, 4]])
        self.assertEqual([x.rank for x in stages], [0, 1, 3, 4])
        self.assertEqual([x.det_squared for x in stages], [1, 1, 16, 144])
        self.assertEqual(stages[1].basis, ((0, 1, 0, 0),))

    def test_rank_two_shear(self):
        stages = canonical_filtration([[10, 3], [3, 1]])
        self.assertEqual([x.rank for x in stages], [0, 2])
        stages = canonical_filtration([[13, 3], [3, 1]])
        self.assertEqual([x.rank for x in stages], [0, 1, 2])
        self.assertEqual(stages[1].basis, ((0, 1),))
        self.assertEqual(stages[2].quotient_det_squared, Fraction(4))

    def test_rank_two_noncoordinate_destabilizer(self):
        stages = canonical_filtration([[5, 6], [6, 8]])
        self.assertEqual([x.rank for x in stages], [0, 1, 2])
        self.assertEqual(stages[1].basis, ((1, -1),))
        self.assertEqual(stages[2].quotient_det_squared, Fraction(4))

    def test_rank_two_stable(self):
        self.assertEqual([x.rank for x in canonical_filtration([[2, 1], [1, 2]])], [0, 2])
        self.assertEqual([x.rank for x in canonical_filtration([[1, 0], [0, 1]])], [0, 2])

    def test_rank_two_small_grams_against_brute_force(self):
        for a, b, c in product(range(1, 9), range(-8, 9), range(1, 9)):
            det = a*c-b*b
            if det <= 0:
                continue
            stages = canonical_filtration([[a, b], [b, c]])
            minimum = min(a*x*x+2*b*x*y+c*y*y for x,y in product(range(-10,11), repeat=2) if x or y)
            self.assertEqual(len(stages) == 3, minimum*minimum < det)
            if len(stages) == 3:
                self.assertEqual(stages[1].det_squared, minimum)

    def test_reject_unsupported_or_invalid(self):
        for g in ([], [[0]], [[1,2],[2,1]], [[1,2],[0,1]], [[1.0]]):
            with self.assertRaises(ValueError):
                canonical_filtration(g)
        with self.assertRaises(NotImplementedError):
            canonical_filtration([[2,1,0],[1,2,0],[0,0,2]])


if __name__ == '__main__':
    unittest.main()
