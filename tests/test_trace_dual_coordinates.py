from fractions import Fraction as F
import unittest

from lattice_filtration_equations.trace_dual_coordinates import (
    coordinate_error_witness, trace_dual_witness
)


class TraceDualCoordinatesTests(unittest.TestCase):
    def test_trace_dual_product_control(self):
        self.assertEqual(trace_dual_witness(), ((0, 1), F(1, 2), 2, (True, False, False, True)))

    def test_place_comparison_and_support_control(self):
        self.assertEqual(coordinate_error_witness(),
                         (True, True, ("input:0",), (F(49, 100), F(1, 10))))
