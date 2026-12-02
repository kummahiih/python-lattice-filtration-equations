from fractions import Fraction as F
import unittest

from lattice_filtration_equations.slope_source_audit import (
    expansiveness_control, line_saturation, parallelogram,
)


class SlopeSourceAuditTests(unittest.TestCase):
    def test_strict_projection_and_index(self):
        self.assertEqual(parallelogram(((1, 0), (0, 1)), (1, 0), (1, 2)),
                         (2, F(4, 5), F(4, 5), 5, True, True))

    def test_orthogonal_equality(self):
        self.assertEqual(parallelogram(((2, 0), (0, 3)), (0, 1), (1, 0)),
                         (1, 3, 1, 1, True, True))

    def test_skew_gram_and_swapped_lines(self):
        G = ((F(2, 3), F(1, 5)), (F(1, 5), F(3, 2)))
        x = parallelogram(G, (1, 2), (-2, 1))
        y = parallelogram(G, (-2, 1), (1, 2))
        self.assertEqual(x[0], 5)
        self.assertEqual(x[2:], y[2:])

    def test_rank_one_saturation_and_invalid_inputs(self):
        G = ((1, 0), (0, 1))
        self.assertEqual(line_saturation(G, (2, -4)), (2, 5, 20))
        with self.assertRaisesRegex(ValueError, "nonzero"):
            line_saturation(G, (0, 0))
        with self.assertRaisesRegex(ValueError, "primitive"):
            parallelogram(G, (2, 0), (0, 1))
        with self.assertRaisesRegex(ValueError, "distinct"):
            parallelogram(G, (1, 0), (-1, 0))

    def test_graph_and_commutativity_do_not_certify_contraction(self):
        self.assertEqual(expansiveness_control(), (True, True, 4, F(1, 4)))
