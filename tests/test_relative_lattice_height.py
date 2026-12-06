import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod

from lattice_filtration_equations.relative_lattice_height import relative_height
from lattice_filtration_equations.rational_height import multiplicative_height
from lattice_filtration_equations.rational_product_formula import MAX_COMPONENT
from lattice_filtration_equations.transformations import Lattice, LatticeMap


class RelativeLatticeHeightTests(unittest.TestCase):
    def test_intersection_fork(self):
        c = relative_height((F(2, 3),))
        self.assertEqual(c.indices, (2, 3))
        self.assertEqual(c.height, 3)
        self.assertEqual(c.squared_covolumes, (1, F(4, 9), 4))
        self.assertEqual(c.left.matrix, ((2,),))
        self.assertEqual(c.right.matrix, ((3,),))
        d, term = c.diagram()
        self.assertTrue(d.check_term(term))
        self.assertEqual(term.sinks, {"K"})
        self.assertEqual(term.sources, {"L", "M"})
        self.assertEqual({(e.source, e.sink) for e in term.operations},
                         {("K", "L"), ("K", "M")})
        self.assertTrue(c.verify())

    def test_reciprocal_and_sign(self):
        q = F(12, 35)
        c, inv, neg = (relative_height((x,)) for x in (q, 1/q, -q))
        self.assertEqual(c.indices, (12, 35))
        self.assertEqual(inv.indices, tuple(reversed(c.indices)))
        self.assertEqual(c.height, inv.height)
        self.assertEqual(c.left, neg.left)
        self.assertEqual(c.right, neg.right)
        self.assertEqual(c.left_ledger.valuations, ((2, 2), (3, 1)))
        self.assertEqual(c.right_ledger.valuations, ((5, 1), (7, 1)))

    def test_integer_inclusions_and_uniform_rank_two(self):
        for scales in ((6,), (2, 3)):
            c = relative_height(scales)
            self.assertEqual(c.indices, (6, 1))
            self.assertEqual(c.squared_covolumes[2], 36)
            self.assertEqual(c.left_ledger.valuations, ((2, 1), (3, 1)))
            self.assertEqual(c.right_ledger.valuations, ())
        c = relative_height((F(2, 3),)*2)
        self.assertEqual(c.indices, (4, 9))
        self.assertEqual(c.height, multiplicative_height(F(2, 3))**2)

    def test_nonuniform_height_is_not_product_of_scalar_heights(self):
        c = relative_height((2, F(1, 3)))
        self.assertEqual(c.indices, (2, 3))
        self.assertEqual(c.height, 3)
        self.assertEqual(prod(map(multiplicative_height, c.scales)), 6)

    def test_cosets_by_independent_grid_count(self):
        scales = [F(a, b) for a in range(1, 5) for b in range(1, 5)]
        for q, r in product(scales, repeat=2):
            c = relative_height((q, r))
            counts = []
            for x in (q, r):
                a, b = x.numerator, x.denominator
                # On the integer grid obtained by multiplying by b,
                # L is bZ and M is aZ. Find their first common point.
                period = next(t for t in range(1, a*b+1)
                              if t % a == t % b == 0)
                counts.append((len(range(0, period, b)),
                               len(range(0, period, a))))
            self.assertEqual(c.indices, (prod(v[0] for v in counts),
                                         prod(v[1] for v in counts)))

    def test_invalid_and_forged_certificates(self):
        for q in ((), (0,), (True,), (0.5,), (1, 1, 1),
                  (MAX_COMPONENT+1,), (F(1, MAX_COMPONENT+1),)):
            with self.subTest(q=q):
                with self.assertRaises(ValueError):
                    relative_height(q)
        c = relative_height((F(2, 3),))
        self.assertFalse(replace(c, left_ledger=c.right_ledger).verify())
        self.assertFalse(replace(c, left_ledger=replace(
            c.left_ledger, valuations=())).verify())
        # Both maps below are valid inclusions, but from a smaller common
        # sublattice, not the actual intersection.
        k = Lattice("K", ((16,),))
        left = LatticeMap(k, c.left.target, ((4,),))
        right = LatticeMap(k, c.right.target, ((6,),))
        from lattice_filtration_equations.rational_product_formula import product_formula
        self.assertFalse(replace(c, left=left, right=right,
                                 left_ledger=product_formula(4),
                                 right_ledger=product_formula(6)).verify())

    def test_replay_rejects_one_shot_scales(self):
        c=relative_height((F(2,3),))
        self.assertTrue(c.verify())
        self.assertFalse(replace(c,scales=iter(c.scales)).verify())
        self.assertFalse(replace(c,scales=list(c.scales)).verify())


if __name__ == "__main__":
    unittest.main()
