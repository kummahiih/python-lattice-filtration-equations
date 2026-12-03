from fractions import Fraction as F
import unittest

from lattice_filtration_equations.hermite_size import (
    hermite_negative_controls, hermite_size_witness,
)


class HermiteSizeTests(unittest.TestCase):
    def test_exact_coordinate_and_metric_volumes(self):
        self.assertEqual(hermite_size_witness(),
                         (((2, 2, -1), 9, 11),
                          (("input:2",), F(3, 22), (4, F(1, 2), F(1, 3))),
                          (True, True, True)))

    def test_failed_hermite_and_primitive_hypotheses(self):
        self.assertEqual(hermite_negative_controls(), (1, True, 2, True))
