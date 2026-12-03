import unittest

from lattice_filtration_equations.trace_degree import (
    degree_comparison_witness,
    trace_comparison_witness,
)


class TraceDegreeTests(unittest.TestCase):
    def test_trace_of_whole_form(self):
        self.assertEqual(trace_comparison_witness(), ((1, -2), -2, (2, 4)))

    def test_strict_weak_and_coupling_controls(self):
        self.assertEqual(degree_comparison_witness(),
                         ((4, 2, 8, 4), (False, True, True, False), (True, False)))
