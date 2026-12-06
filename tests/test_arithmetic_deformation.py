import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.arithmetic_deformation import (
    arithmetic_deformation, shear_example,
)
from lattice_filtration_equations.arithmetic_rotation import arithmetic_rotation
from lattice_filtration_equations.geometry import geometric_lattice
from lattice_filtration_equations.level_geometry import LevelStructure
from lattice_filtration_equations.rational_twists import FiniteRationalTwists, RationalTwist
from lattice_filtration_equations.transformations import Lattice


class ArithmeticDeformationTests(unittest.TestCase):
    def setUp(self):
        self.model = shear_example()

    def test_independent_shear_constraints(self):
        m = self.model
        a = arithmetic_deformation(m, ((2, ("I", "X")),))
        b = arithmetic_deformation(m, ((2, ("I", "Y")),))
        c = arithmetic_deformation(m, ((2, ("I", "X", "Y")),))
        self.assertEqual(a.level.kernel, ((1, 0), (0, 2)))
        self.assertEqual(b.level.kernel, ((2, 0), (0, 1)))
        self.assertEqual(c.level.kernel, ((2, 0), (0, 2)))
        self.assertEqual((a.index, b.index, c.index), (2, 2, 4))
        self.assertEqual(c.ledger.valuations, ((2, 2),))
        self.assertEqual(c.inclusion.source.det_squared, 16)
        self.assertTrue(c.verify())
        self.assertNotEqual(a.level.label((1, 0)), b.level.label((1, 0)))
        self.assertEqual(tuple(t.volume_squared for t in m.twists), (1, 1, 1))
        self.assertEqual(geometric_lattice(c.geometric_term("X")).determinant, 1)

    def test_same_constraint_does_not_double_count(self):
        m = FiniteRationalTwists(self.model.twists + (
            RationalTwist(Lattice("Z", ((1, 0), (0, 1))), ((1, F(3, 2)), (0, 1))),
        ))
        c = arithmetic_deformation(m, ((2, ("I", "X", "Z")),))
        self.assertEqual(c.index, 2)
        self.assertTrue(c.verify())

    def test_prime_schedule_and_direct_residue_reference(self):
        m = FiniteRationalTwists(self.model.twists + (
            RationalTwist(Lattice("Z", ((1, 0), (0, 1))), ((1, F(1, 3)), (0, 1))),
        ))
        schedule = ((2, ("I", "X", "Y")), (3, ("I", "Z")))
        c = arithmetic_deformation(m, schedule)
        self.assertEqual(c.level.kernel, ((2, 0), (0, 6)))
        self.assertEqual(c.index, 12)
        good = 0
        for x,y in product(range(6), repeat=2):
            expected = x % 2 == 0 and y % 6 == 0
            self.assertEqual(c.level.label((x,y)) == (0,0), expected)
            self.assertEqual(all(m.integral_at((x,y),p,names)
                                 for p,names in schedule), expected)
            good += expected
        self.assertEqual(36//good, c.index)
        self.assertEqual(arithmetic_deformation(m, ()).index, 1)
        self.assertEqual(arithmetic_deformation(m, ((3, ("I", "X")),)).index, 1)

    def test_rotation_regression_and_inverse(self):
        r = arithmetic_rotation()
        c = arithmetic_deformation(r.model, ((5, ("I", "T")),))
        self.assertEqual(c.level.kernel, r.source_level.kernel)
        inverse = RationalTwist(Lattice("R", ((1,0),(0,1))),
                                ((F(3,5), F(4,5)), (-F(4,5), F(3,5))))
        m = FiniteRationalTwists(r.model.twists + (inverse,))
        c = arithmetic_deformation(m, ((5, ("I", "T", "R")),))
        self.assertEqual(c.index, 25)
        self.assertEqual(c.level.kernel, ((5,0),(0,5)))

    def test_rank_one_and_local_not_global(self):
        m = FiniteRationalTwists((
            RationalTwist(Lattice("I", ((1,),)), ((1,),)),
            RationalTwist(Lattice("T", ((1,),)), ((F(1,6),),)),
        ))
        c = arithmetic_deformation(m, ((2, ("I","T")),))
        self.assertEqual(c.index, 2)
        self.assertEqual(c.level.kernel, ((2,),))
        self.assertTrue(c.verify())

    def test_wrong_kernel_and_schedule(self):
        m = self.model
        c = arithmetic_deformation(m, ((2, ("I","X")),))
        wrong = LevelStructure(c.level.lattice, ((2,0),(0,1)))
        self.assertFalse(replace(c, level=wrong).verify())
        self.assertFalse(replace(c, conditions=()).verify())
        self.assertFalse(replace(c, witnesses=()).verify())
        for schedule in (((4, ("I","X")),), ((2, ("X",)),),
                         ((2, ("I",)), (2, ("I","Y")))):
            with self.assertRaises(ValueError):
                arithmetic_deformation(m, schedule)

    def test_replay_checks_nested_local_witnesses(self):
        c=arithmetic_deformation(self.model,((2,("I","X")),))
        self.assertTrue(c.verify())
        m,row=c.conditions[0]
        self.assertFalse(replace(c,conditions=((float(m),row),)).verify())
        p,checked=c.witnesses[0]
        name,w=checked[0]
        forged=replace(w,loss=float(w.loss))
        self.assertFalse(forged.verify())
        self.assertFalse(replace(c,witnesses=((p,((name,forged),*checked[1:])),)).verify())


if __name__ == "__main__":
    unittest.main()
