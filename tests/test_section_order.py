"""Finite-horizon order search versus all permutations of actual circuits."""
from fractions import Fraction as F
from itertools import permutations
from unittest import TestCase

from lattice_filtration_equations.delay_filtration import uniform_order
from lattice_filtration_equations.filter_equations import sections
from lattice_filtration_equations.section_order import horizon_order


def feasible_orders(poles, n):
    """Compare exact indices. The all-state domain lies in the output domain."""
    names = tuple(f"s{i}" for i in range(len(poles)))
    external = sections(poles).observe(n).integral_source().index
    for order in permutations(range(len(poles))):
        net = sections(tuple(poles[i] for i in order))
        if net.observe(n, names).integral_source().index == external:
            yield order


class HorizonOrderTests(TestCase):
    def test_permutation_reference(self):
        a, b, c = F(1, 2), F(1, 3), F(1, 4)
        for poles in ((a,), (a, b), (b, c), (a, b, a), (b, c, F(1, 6)),
                      (F(3, 5), F(2, 7), F(1, 5)), (a, b, c, F(2, 5))):
            for n in (1, 2, 3):
                with self.subTest(poles=poles, n=n):
                    orders = list(feasible_orders(poles, n))
                    self.assertEqual(horizon_order(poles, n), orders[0] if orders else None)

    def test_passing_prefix_can_be_a_dead_end(self):
        # Gain 16/27. Section zero first sends 27 to 24, but neither
        # remaining section keeps 24 integral. A different first step works.
        poles = (F(1, 9), F(2, 9), F(1, 7))
        self.assertEqual(list(feasible_orders(poles, 1)), [(1, 2, 0)])
        self.assertEqual(horizon_order(poles, 1), (1, 2, 0))

    def test_horizon_changes_feasibility(self):
        poles = (F(1, 3), F(1, 4), F(1, 6))
        self.assertIsNone(uniform_order(poles))
        self.assertEqual(horizon_order(poles, 1), (0, 1, 2))
        self.assertIsNone(horizon_order(poles, 2))

    def test_two_tick_witness(self):
        poles = (F(1, 2), F(1, 3), F(1, 2))
        self.assertEqual(horizon_order(poles, 1), (0, 1, 2))
        self.assertEqual(horizon_order(poles, 2), (1, 0, 2))
        bad = sections(poles).run({"x": (6, -8)})
        self.assertEqual(bad["s0"], (3, F(-5, 2)))
        self.assertEqual(bad["s2"], (1, 0))
        good = sections((poles[1], poles[0], poles[2])).run({"x": (6, -8)})
        self.assertEqual(good["s2"], bad["s2"])
        for name in ("s0", "s1", "s2"):
            self.assertTrue(all(x.denominator == 1 for x in good[name]))

    def test_exact_inputs(self):
        for bad in ((), (True,), (0.25,), (1,), (0,), (F(-1, 2),)):
            with self.assertRaises(ValueError):
                horizon_order(bad, 1)
        for n in (False, True, 0, -2, 1.5):
            with self.assertRaises(ValueError):
                horizon_order((F(1, 2),), n)
