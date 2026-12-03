from fractions import Fraction as F
import unittest

from lattice_filtration_equations.slope_finiteness import UNIT_GRAM, scan_planes


class SlopeFinitenessTests(unittest.TestCase):
    def test_exact_unit_height_counts(self):
        for bound, vectors, planes in ((0, 0, 0), (1, 6, 6), (2, 36, 30)):
            c = scan_planes(UNIT_GRAM, bound)
            self.assertEqual((len(c.bounded_vectors), len(c.planes)), (vectors, planes))
        self.assertEqual(len(scan_planes(UNIT_GRAM, F(3, 2)).planes), 6)

    def test_short_nonplanes_and_nonprimitive_multiples(self):
        c = scan_planes(UNIT_GRAM, 4)
        nonplane = (1, 0, 0, 0, 0, 1)
        multiple = (2, 0, 0, 0, 0, 0)
        self.assertIn(nonplane, c.primitive_vectors)
        self.assertNotIn(nonplane, c.planes)
        self.assertIn(multiple, c.bounded_vectors)
        self.assertNotIn(multiple, c.primitive_vectors)
        self.assertIn((1, 0, 0, 0, 0, 0), c.planes)

    def test_skew_coordinates_need_inverse_gram_bound(self):
        G = ((1, 3, 0, 0), (3, 10, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
        c = scan_planes(G, 1)
        self.assertEqual(len(c.planes), 6)
        self.assertGreaterEqual(c.coordinate_bounds[1], 3)
        self.assertIn((0, 3, 0, -1, 0, 0), c.planes)

    def test_invalid_budget_and_height(self):
        with self.assertRaisesRegex(ValueError, "exceeds"):
            scan_planes(UNIT_GRAM, 4, max_box_points=15)
        with self.assertRaisesRegex(ValueError, "exact"):
            scan_planes(UNIT_GRAM, 4.0)
        with self.assertRaisesRegex(ValueError, "rank four"):
            scan_planes(((1,),), 1)
