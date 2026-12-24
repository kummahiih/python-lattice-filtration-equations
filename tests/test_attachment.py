"""CCXIX. Test the marked flag, exact thresholds, contacts and error laws."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.euclidean_minima import closest_point
from lattice_filtration_equations.planar_attachment import planar_attachment
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, change_basis, identity_matrix, prefix_quotient,
)


SQUARE = Lattice("square", identity_matrix(2))
TRIANGLE = Lattice("triangle", ((2, -1), (-1, 2)))
SKEW = Lattice("skew", ((5, -2), (-2, F(11, 2))))


def difference(x, y):
    return tuple(i-j for i, j in zip(x, y))


def apply(g, x):
    return tuple(a*x[0]+b*x[1] for a, b in g)


def pair(u, v):
    return sum(a*b for a, b in zip(u, v))


class AttachmentTests(unittest.TestCase):
    def test_slope_wall_and_attachment(self):
        for h, ranks in ((F(3, 4), (0, 1, 3)), (1, (0, 3)), (F(5, 4), (0, 2, 3))):
            c = planar_attachment(SQUARE, (0, 0), h)
            self.assertEqual(canonical_small_filtration(c.lattice.gram).vertices, ranks)
            self.assertEqual(c.canonical, h > 1)
        for t in ((0, 0), (F(1, 2), 0), (F(1, 5), F(-2, 5)), (F(14, 47), F(35, 47))):
            c = planar_attachment(SKEW, t, 6)
            self.assertTrue(c.canonical)
            self.assertEqual(canonical_small_filtration(c.lattice.gram).vertices, (0, 2, 3))
            self.assertEqual(prefix_quotient(c.lattice, 2, "B").map.target.gram, ((6,),))
            self.assertEqual(c.covering_deficit == 0, c.order in (1, 47))
            self.assertEqual(c.mean_deficit == 0, c.order == 1)
            for x, y, s in c.witnesses:
                pos = (x-s*t[0], y-s*t[1], s)
                self.assertEqual(closest_point(c.lattice, pos).distance_squared, c.covering_squared)

    def test_all_exceptional_orders_and_common_index(self):
        for m in range(3, 15):
            a = Lattice("plane", ((m-1, -1), (-1, m-1)))
            t = F(-1, m), F(1, m)
            c = planar_attachment(a, t, m)
            product_case = planar_attachment(a, (0, 0), m)
            self.assertTrue(c.canonical)
            self.assertEqual(c.order, m)
            self.assertEqual(len(c.equality_classes), 3)
            self.assertEqual(c.covering_squared, product_case.covering_squared)
            self.assertEqual(c.crossing_threshold, F(2*(m-2), m))
            self.assertLess(c.normalized_second_moment.compare(product_case.normalized_second_moment), 0)
            self.assertEqual(tuple(2*x % 1 for x in t) in c.equality_classes, m == 3)
            # Same orthogonal sublattice at index m in both extensions.
            index_step = ((1, 0, 1), (0, 1, -1), (0, 0, m))
            common = planar_attachment(a, (0, 0), m**3).lattice
            self.assertTrue(LatticeMap(common, c.lattice, index_step).is_isometric_embedding)
            self.assertTrue(LatticeMap(common, product_case.lattice,
                                       ((1, 0, 0), (0, 1, 0), (0, 0, m))).is_isometric_embedding)

    def test_rectangular_formulas_on_full_grids(self):
        for a, b in ((1, 1), (2, 3)):
            plane = Lattice("rectangle", ((a, 0), (0, b)))
            for i, j in product(range(6), repeat=2):
                t = F(i, 6), F(j, 6)
                c = planar_attachment(plane, t, 4)
                u, v = (z*x*(1-x) for z, x in zip((a, b), t))
                self.assertEqual(c.canonical, a == b)
                self.assertEqual(c.crossing_threshold, u+v)
                self.assertEqual(c.mean_deficit, (u*u+v*v)/48)
                self.assertEqual(c.covering_deficit, (u+v)/2-(u+v)**2/16)
                self.assertEqual(c.equality_classes, ((0, 0),))

    def test_contacts_and_coincident_sides(self):
        c = planar_attachment(SQUARE, (-1, 3), 2)
        self.assertEqual((c.attachment_class, c.order, c.split), ((0, 0), 1, True))
        self.assertEqual(sorted(len(p.vertices) for p in c.overlaps), [1]*4+[2]*4+[4])
        self.assertEqual(c.overlaps[4].incidence[:6], c.overlaps[4].incidence[6:])
        self.assertEqual(c.overlaps, planar_attachment(SQUARE, (0, 0), 2).overlaps)
        t = F(1, 3), F(2, 3)
        c = planar_attachment(TRIANGLE, t, 4)
        self.assertEqual(sorted((p.area, p.integral_squared) for p in c.overlaps),
                         [(0, 0)]*3 + [(F(1, 3), F(2, 81))]*3)
        self.assertEqual((c.mean_deficit, c.covering_deficit), (F(1, 216), 0))
        self.assertEqual((c.covering_squared, c.mean_squared_error), (F(5, 3), F(131, 216)))

    def test_can_require_new_vertices(self):
        c = planar_attachment(TRIANGLE, (0, F(1, 12)), 4)
        self.assertEqual(c.covering_squared, F(349, 216))
        for x, y, s in c.witnesses:
            self.assertEqual(s, F(1, 2))
            self.assertNotIn((x, y), c.plane.vertices)
            for p in c.overlaps:
                self.assertNotIn(difference((x, y), p.center), c.plane.vertices)
        c = planar_attachment(SQUARE, (F(1, 2), 0), F(1, 8))
        self.assertEqual(sum(p.excess_squared for p in c.overlaps), F(1, 384))
        self.assertTrue(all(w[:2] not in p.vertices for p in c.overlaps for w in c.witnesses))
        self.assertEqual({w[2] for w in c.witnesses}, {0, 1})

    def test_threshold_by_holes_and_tensor_bounds(self):
        for a in (SQUARE, TRIANGLE, SKEW):
            for i, j in product(range(4), repeat=2):
                t = F(i, 4), F(j, 4)
                c = planar_attachment(a, t, 7)
                r = c.plane.covering_squared
                bound = r-min(closest_point(a, difference(d, t)).distance_squared for d in c.deep_holes)
                self.assertEqual(bound, c.crossing_threshold)
                w = difference(t, closest_point(a, t).point)
                v = apply(a.gram, w)
                tensor = pair(v, apply(c.plane.second_moment, v))
                self.assertLessEqual(tensor, 16*7*c.mean_deficit)
                self.assertLessEqual(7*c.mean_deficit, tensor)
                dist2 = min(closest_point(a, difference(t, e)).distance_squared
                            for e in c.equality_classes)
                chord2 = min(pair(difference(x, y), apply(a.gram, difference(x, y)))
                             for x in c.plane.vertices for y in c.plane.vertices if x != y)
                self.assertLessEqual(chord2*dist2, 64*c.covering_deficit**2)
                self.assertLessEqual(c.covering_deficit**2, r*dist2)
        for a, t in ((TRIANGLE, (F(1, 3), 0)), (SKEW, (F(1, 5), F(2, 9)))):
            h = planar_attachment(a, t, 6).crossing_threshold
            self.assertTrue(planar_attachment(a, t, h).verify(a, t, h))
            with self.assertRaises(ValueError):
                planar_attachment(a, t, h-F(1, 10**30))

    def test_uniform_scaling_and_charts(self):
        t = F(-2, 5), F(1, 3)
        for a in (SKEW, TRIANGLE, SQUARE):
            c = planar_attachment(a, t, 6)
            scale = F(9, 7)
            g = tuple(tuple(x*scale for x in row) for row in a.gram)
            scaled = planar_attachment(Lattice("scaled", g), t, scale*6)
            self.assertEqual(scaled.mean_squared_error, scale*c.mean_squared_error)
            self.assertEqual(scaled.covering_squared, scale*c.covering_squared)
            self.assertEqual(scaled.normalized_second_moment, c.normalized_second_moment)
            self.assertEqual(scaled.witnesses, c.witnesses)
            for b in (((1, 10**25), (0, 1)), ((3, 1), (1, 0)), ((0, 1), (1, 0))):
                arrow = change_basis(a, b, "other")
                other = planar_attachment(arrow.source, apply(arrow.inverse().matrix, t), 6)
                moved = other.transport(arrow)
                self.assertEqual(moved.transport(arrow.inverse()), other)
                self.assertEqual(moved.witnesses, c.witnesses)
                self.assertEqual(moved.mean_squared_error, c.mean_squared_error)
                self.assertEqual([p.vertices for p in moved.overlaps], [p.vertices for p in c.overlaps])
                self.assertEqual(moved.equality_classes, c.equality_classes)

    def test_corruptions_including_zero_measure(self):
        t = F(1, 3), F(2, 3)
        c = planar_attachment(TRIANGLE, t, 4)
        ok = lambda d: d.verify(TRIANGLE, t, 4)
        self.assertTrue(ok(replace(c, spacing_squared=4)))
        self.assertIs(type(replace(c, spacing_squared=4).mean_squared_error), F)
        self.assertFalse(c.verify(TRIANGLE, (t[0]+1, t[1]), 4))
        for i in range(len(c.overlaps)):
            self.assertFalse(ok(replace(c, overlaps=c.overlaps[:i]+c.overlaps[i+1:])))
        for patch in (dict(witnesses=()), dict(witnesses=c.witnesses*2), dict(covering_squared=2),
                      dict(spacing_squared=4.0), dict(translation=(0, 0)), dict(overlaps=c.overlaps[::-1]),
                      dict(plane=replace(c.plane, chart=c.plane.chart.inverse()))):
            self.assertFalse(ok(replace(c, **patch)))
        p = c.overlaps[1]
        for patch in (dict(incidence=p.incidence[:6]), dict(incidence=((),)*12),
                      dict(center=(0, 0)), dict(area=float(p.area)), dict(offset=1),
                      dict(normal=(True, 0)), dict(integral_squared=0), dict(excess_squared=True),
                      dict(vertices=p.vertices[::-1]), dict(vertices=p.vertices*2),
                      dict(vertices=p.vertices[1:])):
            bad = replace(c, overlaps=(c.overlaps[0], replace(p, **patch), *c.overlaps[2:]))
            self.assertFalse(ok(bad), patch)
            with self.assertRaises(ValueError):
                bad.transport(LatticeMap.identity(TRIANGLE))
        for arrow in (LatticeMap.identity(SQUARE), LatticeMap(TRIANGLE, TRIANGLE, ((1, 1), (0, 1)))):
            with self.assertRaises(ValueError):
                c.transport(arrow)

    def test_reject_invalid_geometry(self):
        for t, h in (((1, 2), 0), ((0, 0), -1), ((0, 0), True), ((0, 0), 1.0),
                     ((True, 0), 2), ((0, 0.0), 2), ((0,), 2), ([0, 0], 2)):
            with self.assertRaises(ValueError):
                planar_attachment(SQUARE, t, h)
        for g in (((1, 2), (2, 1)), ((1, 2), (1, 4)), identity_matrix(3), ((1,),)):
            with self.assertRaises(ValueError):
                planar_attachment(Lattice("bad", g), (0, 0), 2)


if __name__ == "__main__":
    unittest.main()
