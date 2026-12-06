import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.gram_bounds import gram_bound, gram_correction
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.denominator_clearing import diagonal_clearing


class GramBoundsTests(unittest.TestCase):
    def setUp(self):
        self.plane = Lattice("plane", ((1, 0), (0, 1)))

    def test_square_rectangle_tilted_and_dependent(self):
        for y, volume, bound in (
                (((1, 0), (0, 1)), 1, 1),
                (((2, 0), (0, 3)), 36, 36),
                (((1, 1), (0, 2)), 4, 5),
                (((1, 2), (0, 0)), 0, 4),
                (((0, 1), (0, 0)), 0, 0)):
            c = gram_bound(self.plane, y)
            self.assertEqual((c.volume_squared, c.hadamard_bound), (volume, bound))
            self.assertTrue(c.verify())
            self.assertEqual(c.independent, volume > 0)

    def test_grid_against_independent_area_formula(self):
        for a, b, c, d in product(range(-2, 3), repeat=4):
            w = gram_bound(self.plane, ((a, b), (c, d)))
            self.assertEqual(w.volume_squared, (a*d-b*c)**2)
            self.assertEqual(w.hadamard_bound-w.volume_squared, (a*b+c*d)**2)

    def test_denominator_correction(self):
        c = diagonal_clearing((F(1, 2), F(1, 3)))
        w = gram_correction(self.plane, c.family, c.global_correction)
        self.assertEqual((w.before.volume_squared, w.determinant_squared,
                          w.after.volume_squared), (F(1, 36), 36, 1))
        self.assertTrue(w.verify())

    def test_rectangular_nonorthogonal_metric(self):
        space = Lattice("space", ((2, 1, 0), (1, 3, 0), (0, 0, 4)))
        y = ((1, 0), (0, 1), (1, 0))
        w = gram_correction(space, y, ((2, 1), (0, F(3, 2))))
        self.assertEqual(w.before.gram, ((6, 1), (1, 3)))
        self.assertEqual(w.before.volume_squared, 17)
        self.assertEqual(w.determinant_squared, 9)
        self.assertEqual(w.after.volume_squared, 153)
        self.assertTrue(w.verify())

    def test_unimodular_and_rank_one(self):
        w = gram_correction(self.plane, ((1, 1), (0, 2)), ((0, 1), (1, 0)))
        self.assertEqual(w.determinant_squared, 1)
        self.assertEqual(w.before.volume_squared, w.after.volume_squared)
        line = Lattice("line", ((3,),))
        w = gram_correction(line, ((F(1, 2),),), ((2,),))
        self.assertEqual((w.before.volume_squared, w.after.volume_squared), (F(3, 4), 3))

    def test_invalid_and_forged(self):
        with self.assertRaises(ValueError):
            gram_correction(self.plane, ((1, 2), (0, 0)), ((1, 0), (0, 1)))
        with self.assertRaises(ValueError):
            gram_correction(self.plane, ((1, 0), (0, 1)), ((1, 0), (0, 0)))
        for y in ((), ((1, 0),), ((True,), (0,)), ((1.0,), (0,)), ((1, 2), (3,))):
            with self.subTest(y=y):
                with self.assertRaises(ValueError):
                    gram_bound(self.plane, y)
        w = gram_correction(self.plane, ((1, 1), (0, 2)), ((2, 0), (0, 1)))
        self.assertFalse(replace(w, determinant_squared=2).verify())
        self.assertFalse(replace(w.before, volume_squared=5).verify())
        self.assertFalse(replace(w, after=w.before).verify())

    def test_replay_rejects_nonexact_and_one_shot_witnesses(self):
        w=gram_correction(self.plane, ((1,0),(0,1)), ((1,0),(0,1)))
        self.assertTrue(w.verify())
        for bad in (replace(w.before,gram=((1.0,0),(0,1))),
                    replace(w.before,volume_squared=True),
                    replace(w.before,hadamard_bound=1.0)):
            self.assertFalse(bad.verify())
            self.assertFalse(replace(w,before=bad).verify())
        self.assertFalse(replace(w,determinant_squared=1.0).verify())
        self.assertFalse(replace(w,correction=iter(w.correction)).verify())


if __name__ == "__main__":
    unittest.main()
