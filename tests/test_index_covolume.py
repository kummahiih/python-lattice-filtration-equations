import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.index_covolume import (
    global_index_covolume, finite_index_covolume,
)
from lattice_filtration_equations.rational_twists import (
    FiniteRationalTwists, RationalTwist, worked_example,
)
from lattice_filtration_equations.transformations import Lattice


class IndexCovolumeTests(unittest.TestCase):
    def setUp(self):
        self.model = worked_example()
        self.y = ((F(1, 2), 0), (0, 1))
        self.u = ((2, 0), (0, 1))

    def test_global_equality_and_strict(self):
        w = global_index_covolume(self.y, self.u)
        self.assertEqual(w.product, 1)
        self.assertTrue(w.verify())
        w = global_index_covolume(((F(3, 2), 0), (0, 1)), self.u)
        self.assertEqual(w.product, 9)
        self.assertTrue(w.verify())
        with self.assertRaises(ValueError):
            global_index_covolume(self.y, ((1, 0), (0, 1)))
        with self.assertRaises(ValueError):
            global_index_covolume(((2,),), ((F(1, 2),),))

    def test_two_primes_and_missing_support(self):
        y = ((F(1, 2), 0), (0, F(1, 3)))
        schedule = ((2, ("I",), "I", self.u),
                    (3, ("I",), "I", ((1, 0), (0, 3))))
        w = finite_index_covolume(self.model, y, schedule)
        self.assertEqual((w.gram_det, w.index_factor, w.volume_factor, w.product),
                         (F(1, 36), 6, 1, 1))
        self.assertTrue(w.verify())
        with self.assertRaises(ValueError):
            finite_index_covolume(self.model, y, schedule[:1])
        self.assertFalse(replace(w, budgets=w.budgets[:1]).verify())
        self.assertFalse(replace(w, index_factor=2).verify())

    def test_nontrivial_twist_and_volume_budget(self):
        m = self.model
        w = finite_index_covolume(m, self.y,
            ((2, ("I", "T"), "T", ((4, 0), (0, 1))),))
        self.assertEqual((w.index_factor, w.volume_factor, w.product), (4, 1, 4))
        self.assertEqual(w.budgets[0].ratio, 4)
        self.assertTrue(w.verify())
        m = FiniteRationalTwists(m.twists + (
            RationalTwist(Lattice("S", ((1, 0), (0, 1))), ((2, 0), (0, 1))),
        ))
        w = finite_index_covolume(m, self.y, ((2, ("I", "S"), "S", self.u),))
        self.assertEqual((w.budgets[0].ratio, w.budgets[0].volume_exponent),
                         (F(1, 4), 2))
        self.assertEqual((w.index_factor, w.volume_factor, w.product), (2, 4, 4))
        self.assertTrue(w.verify())
        self.assertFalse(replace(w, volume_factor=1).verify())

    def test_invalid_common_corrections_and_schedule(self):
        for schedule in (
            ((2, ("I", "T"), "T", self.u),),
            ((2, ("I",), "T", self.u),),
            ((2, ("I",), "I", self.u), (2, ("I",), "I", self.u)),
            ((4, ("I",), "I", self.u),),
        ):
            with self.subTest(schedule=schedule):
                with self.assertRaises(ValueError):
                    finite_index_covolume(self.model, self.y, schedule)
        with self.assertRaises(ValueError):
            finite_index_covolume(self.model, ((1, 2), (0, 0)), ())

    def test_independent_integer_determinant_reference(self):
        for a, b, d in product((1, 2, 3), repeat=3):
            y = ((F(a, 2), F(b, 2)), (0, F(d, 3)))
            u = ((2, 0), (0, 6))
            w = global_index_covolume(y, u)
            # Corrected matrix rows (a, 3b), (0, 2d).
            self.assertEqual(w.product, (2*a*d)**2)
            self.assertTrue(w.verify())

    def test_integral_family_implicit_identity(self):
        w = finite_index_covolume(self.model, ((2, 1), (0, 3)), ())
        self.assertEqual((w.index_factor, w.volume_factor, w.product), (1, 1, 36))
        self.assertTrue(w.verify())

    def test_exact_budget_replay(self):
        w=finite_index_covolume(self.model,self.y,((2,("I",),"I",self.u),))
        self.assertTrue(w.verify())
        self.assertFalse(replace(w,index_factor=float(w.index_factor)).verify())
        self.assertFalse(replace(w,volume_factor=True).verify())
        self.assertFalse(replace(w,family=((0.5,0),(0,1))).verify())
        b=w.budgets[0]
        for bad in (replace(b,loss=float(b.loss)),replace(b,ratio=float(b.ratio)),
                    replace(b,volume_exponent=False),
                    replace(b,corrected_gram_det=float(b.corrected_gram_det))):
            self.assertFalse(replace(w,budgets=(bad,)).verify())


if __name__ == "__main__":
    unittest.main()
