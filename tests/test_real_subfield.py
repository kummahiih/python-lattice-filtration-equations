import unittest

from lattice_filtration_equations.real_subfield import real_subfield_witness


class RealSubfieldTests(unittest.TestCase):
    def test_trace_metric_and_signed_control(self):
        self.assertEqual(real_subfield_witness(),
                         ((1, True), (True, True), (True, True, True), ("output:3",)))
