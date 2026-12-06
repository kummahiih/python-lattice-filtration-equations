import unittest
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.rational_twists import (
    FiniteRationalTwists, RationalTwist, worked_example,
)
from lattice_filtration_equations.transformations import Lattice


class RationalTwistTests(unittest.TestCase):
    def setUp(self):
        self.model = worked_example()

    def test_allowed_intersection(self):
        m = self.model
        self.assertEqual(m.integrality((1, 0), 2, ("I", "T")),
                         (("I", True), ("T", False)))
        self.assertTrue(m.integral_at((1, 0), 2, ("I",)))
        self.assertFalse(m.integral_at((1, 0), 2, ("I", "T")))
        self.assertTrue(m.integral_at((2, 0), 2, ("I", "T")))
        self.assertTrue(m.integral_at((1, 0), 3, ("I", "T")))
        self.assertTrue(m.integral_at((F(1, 3), 0), 2, ("I",)))
        self.assertFalse(m.integral_at((F(1, 3), 0), 3, ("I",)))

    def test_integer_intersection_and_residues(self):
        m = self.model
        c = m.diagonal_integer_intersection(((2, ("I", "T")), (3, ("I", "T"))))
        self.assertEqual(c.left.matrix, ((2, 0), (0, 1)))
        self.assertEqual(c.indices, (2, 1))
        self.assertTrue(c.verify())
        for x, y in product(range(-4, 5), repeat=2):
            self.assertEqual(m.integral_at((x, y), 2, ("I", "T")), x % 2 == 0)
        self.assertEqual(m.diagonal_integer_intersection(((3, ("I", "T")),)).indices, (1, 1))
        self.assertEqual(m.diagonal_integer_intersection(((2, ("I",)),)).indices, (1, 1))

    def test_volume_and_common_correction(self):
        m = self.model
        self.assertEqual(tuple(t.volume_squared for t in m.twists), (1, F(1, 4)))
        self.assertEqual(m.volume_ratio("I", "T"), 4)
        y = ((1, 0), (0, 1))
        u = ((2, 0), (0, 1))
        witnesses = m.common_corrections(y, u, 2, ("I", "T"))
        self.assertEqual(tuple(w.loss for _, w in witnesses), (1, 1))
        self.assertTrue(all(w.verify() for _, w in witnesses))
        with self.assertRaises(ValueError):
            m.common_corrections(y, y, 2, ("I", "T"))

    def test_shared_prime_constraints_take_max_not_sum(self):
        m = FiniteRationalTwists(self.model.twists + (
            RationalTwist(Lattice("S", ((1, 0), (0, 1))), ((F(1, 4), 0), (0, F(1, 3)))),
        ))
        c = m.diagonal_integer_intersection(((2, ("I", "T", "S")), (3, ("I", "S"))))
        self.assertEqual(c.left.matrix, ((4, 0), (0, 3)))
        self.assertEqual(c.indices, (12, 1))
        self.assertEqual(c.left_ledger.valuations, ((2, 2), (3, 1)))
        good = sum(all(m.integral_at((x, y), p, names)
                       for p, names in ((2, ("I", "T", "S")), (3, ("I", "S"))))
                   for x, y in product(range(12), repeat=2))
        self.assertEqual(144 // good, 12)

    def test_nondiagonal_witness_and_metric(self):
        t = RationalTwist(Lattice("S", ((2, 1), (1, 2))), ((1, F(1, 2)), (0, 1)))
        m = FiniteRationalTwists((self.model.twists[0], t))
        self.assertEqual(t.volume_squared, 3)
        self.assertFalse(m.integral_at((0, 1), 2, ("I", "S")))
        self.assertTrue(m.integral_at((0, 2), 2, ("I", "S")))
        with self.assertRaises(ValueError):
            m.diagonal_integer_intersection(((2, ("I", "S")),))
        bad_metric = RationalTwist(Lattice("B", ((F(1, 2), 0), (0, 1))), ((1, 0), (0, 1)))
        m = FiniteRationalTwists((self.model.twists[0], bad_metric))
        with self.assertRaises(ValueError):
            m.integral_at((0, 1), 2, ("I", "B"))
        self.assertTrue(m.integral_at((0, 1), 3, ("I", "B")))

    def test_invalid_inputs(self):
        m = self.model
        for names in ((), ("T",), ("I", "unknown"), ("I", "I")):
            with self.assertRaises(ValueError):
                m.integral_at((1, 0), 2, names)
        with self.assertRaises(ValueError):
            m.integral_at((1, 0), 4, ("I",))
        with self.assertRaises(ValueError):
            m.diagonal_integer_intersection(((2, ("I",)), (2, ("I", "T"))))
        with self.assertRaises(ValueError):
            RationalTwist(Lattice("S", ((1, 0), (0, 1))), ((1, 0), (0, 0)))
        with self.assertRaises(ValueError):
            RationalTwist(Lattice("S", ((1, 0), (0, 1))), ((1, 0), (0, 1.0)))
        with self.assertRaises(ValueError):
            FiniteRationalTwists((m.twists[1],))


if __name__ == "__main__":
    unittest.main()
