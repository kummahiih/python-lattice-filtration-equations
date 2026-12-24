"""CCXIX. Verify edge assignments independently of the category expression."""
import unittest
from dataclasses import replace
from fractions import Fraction as F

from lattice_filtration_equations.advanced_examples import matmul, transpose
from lattice_filtration_equations.attachment_examples import extension_diagram, lift_diagram
from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.dual_examples import determinant
from lattice_filtration_equations.planar_attachment import planar_attachment
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, TransformationDiagram, change_basis, identity_matrix,
    prefix_quotient,
)


def edges(term):
    return {(e.source, e.sink) for e in term.operations}


def apply(u, x):
    return tuple(sum(a*b for a, b in zip(row, x)) for row in u)


class AttachmentDiagramTests(unittest.TestCase):
    plane = Lattice("A", ((2, -1), (-1, 2)))
    t = (F(1, 3), F(2, 3))

    def test_first_integral_orthogonal_lift(self):
        for n in range(1, 7):
            case = planar_attachment(self.plane, (F(1, n), F(2, n)), 4)
            d, term = lift_diagram(case, (1, -2))
            self.assertTrue(d.check_commutes(term))
            self.assertEqual(edges(term), set(d.maps))
            self.assertTrue(d.prove_paths(("N", "L", "B"), ("N", "B")).verify(d))
            flag = canonical_small_filtration(case.lattice.gram)
            self.assertEqual(flag.vertices, (0, 2, 3))
            self.assertEqual([x[-1] for x in flag.stages[1].basis], [0, 0])
            self.assertEqual(d.path("A", "P", "L"), d.maps["A", "L"])
            self.assertEqual(d.path("C", "P", "L").matrix, ((1,), (-2,), (1,)))
            self.assertEqual(d.path("C", "P", "L", "B").matrix, ((1,),))
            self.assertEqual(d.path("A", "L", "B").matrix, ((0, 0),))
            q = prefix_quotient(case.lattice, 2, "B")
            self.assertEqual(q.map, d.maps["L", "B"])
            self.assertEqual(q.lift, ((F(-1, n),), (F(-2, n),), (1,)))
            for k in range(1, n):
                with self.assertRaises(ValueError):
                    LatticeMap(d.nodes["B"], case.lattice, tuple((k*x,) for x, in q.lift))
            # The horizontal generators and the first vertical vector
            # span an orthogonal product of index n in the full lattice.
            vertical = d.maps["N", "L"]
            self.assertEqual(vertical.matrix, ((-1,), (-2,), (n,)))
            frame = tuple(a+b for a, b in zip(d.maps["A", "L"].matrix, vertical.matrix))
            self.assertEqual(abs(determinant(frame)), n)
            self.assertEqual(matmul(transpose(frame), matmul(case.lattice.gram, frame)),
                             ((2, -1, 0), (-1, 2, 0), (0, 0, 4*n*n)))

    def test_same_graph_different_sections_and_noncommuting_assignment(self):
        case = planar_attachment(self.plane, (1, -2), 4)
        good, t = lift_diagram(case, (-1, 2))
        bad, s = lift_diagram(case)
        self.assertEqual(edges(t), edges(s))
        self.assertEqual((t.sinks, t.sources), (s.sinks, s.sources))
        self.assertFalse(good.check_term(s))  # distinct connectors
        self.assertTrue(good.check_commutes(t) and bad.check_commutes(s))
        self.assertEqual(good.nodes, bad.nodes)
        self.assertNotEqual(good.maps["C", "L"], bad.maps["C", "L"])
        self.assertTrue(good.maps["P", "L"].is_isometric_isomorphism)
        self.assertFalse(bad.maps["P", "L"].is_isometric_embedding)
        proof = good.prove_paths(("C", "P", "L"), ("C", "L"))
        self.assertTrue(proof.verify(good))
        self.assertFalse(proof.verify(bad))
        # Change only the section edge. The new graph is well typed but
        # two paths with equal quotient action now disagree in L.
        d = TransformationDiagram(bad.maps[k] if k == ("C", "L") else m
                                  for k, m in good.maps.items())
        c, o = d.C, d.O
        u = o * (c("A", "C")*c("P", "L") + c("P", "N")*c("L", "B")
                 + c("L")*c("B")) * o
        self.assertEqual(edges(t), edges(u))
        self.assertTrue(d.check_term(u))
        self.assertFalse(d.check_commutes(u))
        self.assertNotEqual(d.path("C", "P", "L"), d.path("C", "L"))
        self.assertEqual(d.path("C", "P", "L", "B"), d.path("C", "L", "B"))

    def test_transport_in_independent_charts_and_both_height_orders(self):
        plane = Lattice("base", ((5, -2), (-2, F(11, 2))))
        for u in (((3, 1), (1, 0)), ((1, -3), (0, 1))):
            arrow = change_basis(plane, u, "new")
            for t in ((F(1, 3), F(2, 5)), (0, 0)):
                source = planar_attachment(arrow.source, t, 6)
                for sign in (-1, 1):
                    a, b = apply(u, t)
                    target = planar_attachment(plane, (sign*(a-2), sign*(b+1)), 6)
                    d, term = extension_diagram(source, target, arrow, sign)
                    self.assertTrue(d.check_commutes(term))
                    self.assertEqual(edges(term), set(d.maps))
                    self.assertTrue(d.prove_paths(("A", "L", "L1"),
                                                  ("A", "A1", "L1")).verify(d))
                    self.assertTrue(d.prove_paths(("L", "B", "B1"),
                                                  ("L", "L1", "B1")).verify(d))
                    f = d.maps["L", "L1"]
                    self.assertEqual(f.matrix, ((*u[0], 2), (*u[1], -1), (0, 0, sign)))
                    self.assertEqual(f.pullback(), source.lattice.gram)
                    rev, _ = extension_diagram(target, source, arrow.inverse(), sign)
                    self.assertEqual(rev.maps["L", "L1"].matrix, f.inverse().matrix)
                    # Compare maximizers modulo the plane. For reflection
                    # add one target generator to return to the unit slab.
                    def moved(x, y, s):
                        p, q = apply(u, (x, y))
                        if sign < 0:
                            p += target.translation[0]
                            q += target.translation[1]
                            s = 1-s
                        return p % 1, q % 1, s
                    self.assertEqual({moved(*x) for x in source.witnesses},
                                     {(x % 1, y % 1, s) for x, y, s in target.witnesses})

    def test_reflection_changes_the_redundant_diagonal(self):
        plane = Lattice("square", identity_matrix(2))
        case = planar_attachment(plane, (0, 0), 2)
        mirror = LatticeMap(plane, plane, ((1, 0), (0, -1)))
        moved = case.transport(mirror)
        self.assertNotEqual({f.vector for f in moved.plane.bisectors},
                            {f.vector for f in case.plane.bisectors})
        self.assertEqual(set(moved.plane.facets), set(case.plane.facets))
        self.assertEqual(sorted(len(p.vertices) for p in case.overlaps),
                         [1, 1, 1, 1, 2, 2, 2, 2, 4])
        d, term = extension_diagram(case, case, mirror, -1)
        self.assertTrue(d.check_commutes(term))
        self.assertEqual(d.maps["L", "L1"].matrix, ((1, 0, 0), (0, -1, 0), (0, 0, -1)))

    def test_prescribed_grade_actions_need_not_extend(self):
        case = planar_attachment(self.plane, self.t, 4)
        swap = LatticeMap(self.plane, self.plane, ((0, 1), (1, 0)))
        d, _ = extension_diagram(case, case, swap, -1)
        self.assertEqual(d.maps["L", "L1"].matrix, ((0, 1, 1), (1, 0, 1), (0, 0, -1)))
        ident = LatticeMap.identity(self.plane)
        other = Lattice("other", self.plane.gram)
        wrong = LatticeMap(other, self.plane, identity_matrix(2))
        shear = LatticeMap(self.plane, self.plane, ((1, 1), (0, 1)))
        product = planar_attachment(self.plane, (0, 0), 4)
        self.assertEqual(case.covering_squared, product.covering_squared)
        self.assertLess(case.mean_squared_error, product.mean_squared_error)
        for target, arrow, sign in ((case, swap, 1), (case, ident, -1), (case, wrong, 1),
                                    (case, shear, 1), (case, ident, True), (product, ident, 1),
                                    (planar_attachment(self.plane, self.t, 5), ident, 1),
                                    (replace(case, overlaps=case.overlaps[:-1]), ident, 1)):
            with self.assertRaises(ValueError):
                extension_diagram(case, target, arrow, sign)
        for shift in ((True, 1), (0, 0.0), (1,), (1, F(1, 2))):
            with self.assertRaises(ValueError):
                lift_diagram(case, shift)
        tied = planar_attachment(Lattice("square", identity_matrix(2)), (0, 0), 1)
        with self.assertRaises(ValueError):
            lift_diagram(tied)


if __name__ == "__main__":
    unittest.main()
