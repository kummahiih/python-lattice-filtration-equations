import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.arithmetic_rotation import arithmetic_rotation
from lattice_filtration_equations.geometry import geometric_lattice
from lattice_filtration_equations.level_geometry import LevelStructure


class ArithmeticRotationTests(unittest.TestCase):
    def test_three_four_five(self):
        c = arithmetic_rotation()
        self.assertEqual(c.source_level.kernel, ((5, 3), (0, 1)))
        self.assertEqual(c.image_level.kernel, ((5, 2), (0, 1)))
        self.assertEqual(c.index, 5)
        self.assertEqual(c.source_inclusion.source.det_squared, 25)
        self.assertEqual(c.source_inclusion.source, c.image_inclusion.source)
        self.assertEqual(c.model.twists[1].volume_squared, 1)
        self.assertEqual(c.budget.index_factor, 5)
        self.assertEqual(c.budget.volume_factor, 1)
        self.assertEqual(c.budget.product, 25)
        self.assertEqual(c.budget.budgets[0].loss, 1)
        self.assertTrue(c.verify())

    def test_geometric_turn_and_periodic_motif(self):
        c = arithmetic_rotation()
        a, b = map(geometric_lattice, c.geometric_terms())
        self.assertEqual(a.gram, b.gram)
        self.assertEqual(b.determinant, 1)
        motif = c.source_level.coefficient_crystal()
        self.assertEqual(motif.periods, ((5, 0), (3, 1)))
        self.assertEqual(len(tuple(c.source_level.representatives())), 5)

    def test_level_kernel_against_direct_integer_conditions(self):
        c = arithmetic_rotation()
        for x, y in product(range(-7, 8), repeat=2):
            expected = (3*x-4*y) % 5 == 0 and (4*x+3*y) % 5 == 0
            self.assertEqual(c.source_level.label((x, y)) == (0, 0), expected)
            self.assertEqual(c.model.integral_at((x, y), 5, ("I", "T")), expected)
            inverse_expected = (3*x+4*y) % 5 == 0 and (-4*x+3*y) % 5 == 0
            self.assertEqual(c.image_level.label((x, y)) == (0, 0), inverse_expected)
        self.assertTrue(c.model.integral_at((1, 0), 2, ("I", "T")))
        self.assertFalse(c.model.integral_at((1, 0), 5, ("I", "T")))

    def test_other_rational_rotations(self):
        for a,b,d in ((5,12,13), (7,24,25), (20,21,29), (-3,4,5),
                      (3,-4,5), (0,1,1), (1,0,1), (-1,0,1)):
            with self.subTest(a=a,b=b,d=d):
                c = arithmetic_rotation(F(a,d), F(b,d))
                self.assertEqual(c.index, d)
                self.assertTrue(c.verify())
                c.geometric_terms()
                good = sum((a*x-b*y)%d == 0 and (b*x+a*y)%d == 0
                           for x,y in product(range(d), repeat=2))
                self.assertEqual(good, d)

    def test_reject_wrong_kernel_and_invalid_rotation(self):
        c = arithmetic_rotation()
        wrong = LevelStructure(c.source_level.lattice, ((5, 2), (0, 1)))
        self.assertFalse(replace(c, source_level=wrong).verify())
        self.assertFalse(replace(c, budget=replace(c.budget, index_factor=1)).verify())
        for a,b in ((1,1), (0,0), (0.6,0.8), (True,0)):
            with self.assertRaises(ValueError):
                arithmetic_rotation(a,b)


if __name__ == "__main__":
    unittest.main()
