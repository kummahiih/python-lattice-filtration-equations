import unittest

from lattice_filtration_equations.projection_boolean import boolean_witness, nonadmitted_witness


class ProjectionBooleanTests(unittest.TestCase):
    def test_graph_support_and_relative_top(self):
        self.assertEqual(boolean_witness(),
                         ((True, True, True), (True, True, True), (True, False)))

    def test_nonadmitted_projections_do_not_commute(self):
        self.assertEqual(nonadmitted_witness(), ((True, True), (True, False), False, False))
