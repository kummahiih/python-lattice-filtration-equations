import unittest

from lattice_filtration_equations.weak_weyl_criterion import exact_control, tableau_order_control


class WeakWeylCriterionTests(unittest.TestCase):
    def test_exact_scales_and_integrality_only_on_ordered_term(self):
        r = exact_control()
        self.assertEqual(r.component_scales_squared, (1, 2))
        self.assertTrue(r.cross_blocks_zero)
        self.assertTrue(r.projectors_sum_to_identity)
        self.assertTrue(r.routing_prefix_correct)
        self.assertTrue(r.integral_on_first_term)
        self.assertFalse(r.integral_everywhere)
        self.assertTrue(r.wrong_same_support)
        self.assertFalse(r.wrong_cross_zero)

    def test_right_to_left_prefix_not_just_final_weight(self):
        r = tableau_order_control()
        self.assertTrue(r.semistandard)
        self.assertEqual(r.prefixes_from_zero, ((0, 0), (0, 1), (1, 1)))
        self.assertTrue(r.final_shape)
        self.assertFalse(r.dominant_from_zero)
        self.assertTrue(r.dominant_from_one)
        self.assertTrue(r.reversed_prefix_below)
