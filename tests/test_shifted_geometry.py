"""Canonical and typed controls for the four index-eight shear classes."""
import unittest
from fractions import Fraction as F

from lattice_filtration_equations.shifted_sections import adapted_smith
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, TransformationDiagram,
)


I = ((1, 0), (0, 1))


def basis(t):
    return ((4, t), (0, 2))


class ShiftedGeometryTests(unittest.TestCase):
    def test_shear_classes(self):
        g = ((2, 0), (0, 7))
        for t in range(4):
            with self.subTest(t=t):
                a = adapted_smith(g, I, basis(t), 2, (0, 1, 2))
                c = a.comparison
                self.assertEqual(c.cumulative, (0, -2, -3))
                self.assertEqual(c.right_quotients, (32, 28))
                self.assertEqual(c.primary_stage_orders(), ((1, 4, 8), (1, 1, 1)))
                self.assertEqual(c.sum_defects, (1, 1, 1))
                self.assertEqual(a.grades, ((2,), (1,)))
                self.assertEqual(a.exponents, (0, 3) if t % 2 else (1, 2))
                self.assertEqual(a.square_gap, 4 if t % 2 else 0)
                self.assertEqual(a.degree_bounds(1), (-3, 0) if t % 2 else (-2, -1))
                self.assertEqual(a.local_frame is None, t % 2 == 1)
                self.assertEqual(a.integral_frame is None, t % 2 == 1)
                for k in range(-1, 5):
                    self.assertEqual(a.defects(k), (0, t % 2 if k in (1, 2) else 0))
                # Both t=0 and t=2 admit a frame. Only t=0 is unstable.
                self.assertEqual(len(c.canonical_flags()[1]), 3 if t == 0 else 2)

    def test_exact_stability_walls(self):
        # At |b| >= 2 the squared norm (4a+tb)^2 + 4zb^2 exceeds 16.
        # At |b| = 1 reduce t modulo four, and at b = 0 take |a| = 1.
        for z in (F(101, 100), 2, F(3482, 1000), F(3483, 1000), F(7, 2),
                  F(399, 100), 4, F(401, 100)):
            for t, residue in enumerate((0, 1, 2, -1)):
                with self.subTest(t=t, z=z):
                    g = ((1, 0), (0, z))
                    c = adapted_smith(g, I, basis(t), 2, (0, 1, 2)).comparison
                    old, new = c.inherited_flags()
                    self.assertTrue(old.canonical)
                    self.assertEqual(new.canonical, z > 4)
                    stages = c.canonical_flags()[1]
                    shortest = min(16, 4*z + residue**2)
                    if shortest**2 >= 64*z:
                        self.assertEqual(tuple(map(len, stages)), (0, 2))
                    else:
                        self.assertEqual(tuple(map(len, stages)), (0, 1, 2))
                        x, y = (4, 0) if z > 4 else (residue, 2)
                        self.assertIn(stages[1][0], ((x, y), (-x, -y)))

    def test_shear_square(self):
        g = ((2, 0), (0, 7))
        source, target = Lattice("L", g), Lattice("N", g)
        a = Lattice("A", ((32, 0), (0, 28)))
        b = Lattice("B", ((32, 16), (16, 36)))
        left, right = LatticeMap(a, source, basis(0)), LatticeMap(b, target, basis(2))
        top = LatticeMap(a, b, I)
        self.assertTrue(left.is_isometric_embedding and right.is_isometric_embedding)
        self.assertFalse(top.is_isometric_embedding)
        # Both maps act identically on the horizontal line and the quotient.
        shear = ((1, 1), (0, 1))
        for matrix, commutes in ((shear, True), (I, False)):
            bottom = LatticeMap(source, target, matrix)
            self.assertEqual(bottom.is_isometric_embedding, matrix == I)
            d = TransformationDiagram((left, right, top, bottom))
            c, o = d.C, d.O
            term = o * (c("A") * c("L", "B") * c("N")) * o
            expanded = o * ((c("A") * c("L", "B")) + (c("L", "B") * c("N"))) * o
            self.assertTrue(d.check_term(term))
            self.assertEqual(d.check_commutes(term), commutes)
            self.assertEqual(d.verify_rewrite(term, expanded), commutes)
            proof = d.prove_paths(("A", "L", "N"), ("A", "B", "N"))
            self.assertEqual(proof.verify(d), commutes)
