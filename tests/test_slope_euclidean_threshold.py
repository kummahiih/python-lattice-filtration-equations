import unittest
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.slope_euclidean_threshold import orthogonal_threshold, worked_example


class EuclideanThresholdTests(unittest.TestCase):
    def test_strict_outside_and_long_inside(self):
        c = worked_example()
        self.assertEqual((c.axes, c.det_sq, c.cap_det_sq, c.quotient_min_sq),
                         ((0,), F(1, 4), 1, 4))
        self.assertEqual(c.short_indices, (0, 1, 2))
        self.assertEqual(c.in_cut_indices, (0, 1, 2, 3))

    def test_tied_axes_and_endpoint_conventions(self):
        e = (F(1, 4), 4, F(1, 4))
        self.assertEqual(orthogonal_threshold(e, F(1, 8)).axes, ())
        t = orthogonal_threshold(e, F(1, 4), tuple(product(range(-1, 2), repeat=3)))
        self.assertEqual((t.axes, t.det_sq, t.cap_det_sq), ((0, 2), F(1, 16), F(1, 16)))
        self.assertEqual(orthogonal_threshold(e, 4).quotient_min_sq, None)
        self.assertEqual(orthogonal_threshold((), 1, ((),)).in_cut_indices, (0,))

    def test_exact_input(self):
        for d, t, v in (((1.0,), 1, ()), ((1,), 0, ()), ((1,), 1, ((1, 0),))):
            with self.assertRaises(ValueError):
                orthogonal_threshold(d, t, v)
