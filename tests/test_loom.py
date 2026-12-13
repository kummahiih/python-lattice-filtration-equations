"""Finite checks for the CLII performance."""
from collections import defaultdict
import unittest

from lattice_filtration_equations.loom import (
    DURATION, TURN, crossings, grating, level, render,
)


class LoomTests(unittest.TestCase):
    def test_reflected_pairs(self):
        rings = defaultdict(list)
        for phase, radius in crossings():
            self.assertTrue(0 < phase < 1)
            rings[radius].append(phase)
        self.assertEqual(len(rings), 22)
        for phases in rings.values():
            self.assertEqual(len(phases), 2)
            self.assertAlmostEqual(sum(phases), 1.0)

    def test_gratings(self):
        self.assertEqual(grating(0, 7, 0), 1)
        self.assertEqual(grating(0, 7, .5), 0)
        for t in (0, .023, .2, .875):
            self.assertAlmostEqual(grating(t, 7, .13), grating(t+1, 7, .13))
        self.assertEqual(level(4, 0), 0)
        self.assertEqual(7*TURN+4, DURATION)

    def test_invalid_rate(self):
        with self.assertRaises(ValueError):
            render(None, 0)
