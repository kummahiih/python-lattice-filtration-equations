"""CCXVIII certificates, metric and combinatorial walls, and typed maps."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from xml.etree import ElementTree

from lattice_filtration_equations.advanced_examples import matmul, transpose
from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.euclidean_minima import closest_point
from lattice_filtration_equations.glue_extension import Enlargement
from lattice_filtration_equations.packing_covering import orthogonal_radii
from lattice_filtration_equations.planar_examples import (
    index_eight, product_diagram, reduction_diagram, scaled_d4_contacts,
)
from lattice_filtration_equations.planar_voronoi import planar_voronoi
from lattice_filtration_equations.quantization import orthogonal_quantization
from lattice_filtration_equations.theta_cosets import coset_shell_counts
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, change_basis, identity_matrix, prefix_quotient,
)


def plane(a, b, c):
    return Lattice("L", ((a,b), (b,c)))


def mapped(matrix, vertices):
    return transpose(matmul(matrix, transpose(vertices)))


def ranks(cell):
    return tuple(s.rank for s in rational_filtration(cell.lattice.gram))


def edges(term):
    return {(e.source, e.sink) for e in term.operations}


class PlanarTests(unittest.TestCase):
    def test_rectangles_and_touching_redundant_diagonal(self):
        for lattice in (plane(1,0,1), plane(7,0,F(2,3)), plane(1,0,10**40)):
            c = planar_voronoi(lattice)
            radii, q = orthogonal_radii(lattice), orthogonal_quantization(lattice)
            self.assertEqual((c.packing_squared, c.covering_squared),
                             (radii.packing_squared, radii.covering_squared))
            self.assertEqual(c.normalized_second_moment, q.normalized_second_moment)
            self.assertEqual(c.mean_squared_error, q.mean_squared_error)
            self.assertEqual(c.second_moment, ((F(1,12),0),(0,F(1,12))))
            self.assertEqual(sorted(len(f.incidence) for f in c.bisectors), [1,1,2,2,2,2])
            self.assertFalse(replace(c, bisectors=c.facets).verify(lattice))

    def test_gauss_equalities_scaling_and_degeneracy(self):
        for a,b,c,count in ((2,1,2,6), (2,-1,7,6), (4,-1,4,6), (4,0,4,4),
                            (2,F(-1,10**60),7,6), (2,0,7,4)):
            cell = planar_voronoi(plane(a,b,c))
            self.assertEqual(len(cell.facets), count)
            for x in cell.vertices:
                hit = closest_point(cell.lattice, x)
                self.assertEqual(hit.distance_squared, cell.covering_squared)
                self.assertEqual(hit.multiplicity, 3 if b else 4)
            t = F(7,11)
            scaled = planar_voronoi(plane(a*t,b*t,c*t))
            self.assertEqual((scaled.vertices, scaled.second_moment, scaled.relevant_vectors),
                             (cell.vertices, cell.second_moment, cell.relevant_vectors))
            self.assertEqual(scaled.lattice.det_squared, t*t*cell.lattice.det_squared)
            for field in ("packing_squared", "covering_squared", "mean_squared_error"):
                self.assertEqual(getattr(scaled, field), t*getattr(cell, field))
            self.assertEqual(scaled.euclidean_integral_squared, t**4*cell.euclidean_integral_squared)
            self.assertEqual(scaled.normalized_second_moment, cell.normalized_second_moment)

    def test_omitting_diagonals_gives_a_false_corner(self):
        cell = planar_voronoi(plane(2,-1,2))
        corner = (1,1)
        self.assertEqual(cell.covering_squared, F(2,3))
        self.assertEqual(cell.mean_squared_error, F(5,18))
        self.assertEqual(cell.normalized_second_moment.radicand, F(25,3888))
        for f in cell.facets:
            value = sum(a*b for a,b in zip(f.normal, corner))
            self.assertEqual(value > f.bound, f.vector == corner)
        for f in cell.facets:
            remaining = tuple(g for g in cell.facets if g != f)
            self.assertFalse(replace(cell, bisectors=remaining).verify(cell.lattice))

    def test_certificate_tampering(self):
        l = plane(3,-1,5)
        cell = planar_voronoi(l)
        v, rows = cell.vertices, cell.bisectors
        wrong = change_basis(l, ((1,9),(0,1)), "bad")
        self.assertEqual((cell.covering_squared, cell.mean_squared_error), (F(45,28), F(53,84)))
        for patch in (dict(chart=wrong), dict(chart=cell.chart.inverse()),
                      dict(vertices=v[:-1]), dict(vertices=v[::-1]),
                      dict(vertices=(v[0],v[2],v[1],*v[3:])), dict(vertices=v[1:]+v[:1]),
                      dict(vertices=(tuple(map(float,v[0])),*v[1:])),
                      dict(coordinate_area=True), dict(coordinate_area=1.0),
                      dict(covering_squared=2), dict(bisectors=rows*2),
                      dict(second_moment=((0,0),(0,0))), dict(second_moment=[*cell.second_moment])):
            self.assertFalse(replace(cell, **patch).verify(l), patch)
        for patch in (dict(bound=3.0), dict(normal=(0,0)), dict(vector=(True,0)),
                      dict(incidence=(False,True)), dict(incidence=()), dict(bound=4)):
            bad = replace(rows[0], **patch)
            self.assertFalse(replace(cell, bisectors=(bad,*rows[1:])).verify(l))
        exact = tuple(replace(f, normal=tuple(map(int,f.normal)), bound=int(f.bound)) for f in rows)
        self.assertTrue(replace(cell, bisectors=exact).verify(l))
        self.assertFalse(cell.verify(plane(3,1,5)))
        self.assertFalse(cell.verify(Lattice("other", l.gram)))
        for invalid in (((1,2),(2,1)), ((1,2),(2,4)), ((1,2),(1,5)),
                        ((True,0),(0,1)), ((1,0),(0,1.0)), ((1,),), identity_matrix(3)):
            with self.assertRaises(ValueError):
                planar_voronoi(Lattice("bad", invalid))

    def test_independent_charts_and_typed_square(self):
        for l in (plane(2,1,2), plane(1,0,4), plane(3,-1,F(15,2))):
            original = planar_voronoi(l)
            for i, t in enumerate((((0,1),(1,0)), ((-1,8),(0,1)), ((3,2),(4,3)),
                                   ((1,10**24),(0,1)))):
                arrow = change_basis(l, t, "T"+str(i))
                c = planar_voronoi(arrow.source)
                moved = c.transport(arrow)
                self.assertEqual(set(mapped(t, c.vertices)), set(original.vertices))
                self.assertEqual(moved.vertices, original.vertices)
                self.assertEqual(set(moved.facets), set(original.facets))
                self.assertEqual(moved.second_moment, original.second_moment)
                self.assertEqual(moved.transport(arrow.inverse()), c)
                d, term = reduction_diagram(arrow)
                self.assertTrue(d.check_term(term) and d.check_commutes(term))
                self.assertEqual(len(edges(term)), 4)
                self.assertEqual(d.path(arrow.source.name+"_red", l.name+"_red", l.name),
                                 c.chart.then(arrow))

    def test_same_radius_different_flags_and_cubic(self):
        cells = tuple(map(planar_voronoi, (plane(45,-7,46), plane(33,-16,69))))
        self.assertEqual(tuple(map(ranks, cells)), ((0,2), (0,1,2)))
        self.assertNotEqual(cells[0].mean_squared_error, cells[1].mean_squared_error)
        for c in cells:
            d, m, h = c.lattice.det_squared, c.mean_squared_error, c.covering_squared
            self.assertEqual((d,h), (2021,F(79695,4042)))
            for x in c.conorms:
                self.assertEqual(x**3-(6*m+2*h)*x**2+d*x-d*(6*m-2*h), 0)

    def test_shifted_sections_and_glue(self):
        c0, x = index_eight(0)
        c2, y = index_eight(2)
        for case in (c0,c2):
            self.assertEqual(case.exponents, (1,2))
            self.assertEqual(case.comparison.right_quotients, (32,28))
            self.assertEqual(case.square_gap, 0)
            self.assertIsNotNone(case.integral_frame)
        self.assertEqual((ranks(x), ranks(y)), ((0,1,2),(0,2)))
        self.assertEqual((x.covering_squared,x.mean_squared_error), (15,5))
        self.assertEqual((y.covering_squared,y.mean_squared_error), (F(81,7),F(101,21)))
        self.assertLess(y.normalized_second_moment.compare(x.normalized_second_moment), 0)
        self.assertEqual(mapped(((4,2),(0,2)), y.vertices),
                         ((-2,F(5,7)),(-2,F(-5,7)),(0,F(-9,7)),
                          (2,F(-5,7)),(2,F(5,7)),(0,F(9,7))))
        block = Lattice("K", ((32,0),(0,112)))
        for v, cell in (((0,1),x), ((1,1),y)):
            ext = Enlargement.from_generators(block, "M", 2, (v,))
            self.assertEqual(ext.glue(), {(0,0),v})
            self.assertEqual(ext.lattice, cell.lattice)
            self.assertEqual(ext.index, 2)
            with self.assertRaises(ValueError):
                planar_voronoi(block).transport(ext.inclusion)

    def test_figure_in_ambient_coordinates(self):
        svg = Path(__file__).resolve().parents[1] / "doc/images/planar-voronoi.svg"
        shapes = ElementTree.parse(svg).findall(".//{http://www.w3.org/2000/svg}polygon")
        self.assertEqual(len(shapes), 2)
        for k, shape in enumerate(shapes, 1):
            points = tuple(tuple(map(int, pair.split(","))) for pair in shape.get("points").split())
            cell = index_eight(k)[1]
            ambient = mapped(((4,k),(0,2)), cell.vertices)
            self.assertEqual(points, tuple((84*x,-84*y) for x,y in ambient))

    def test_stability_walls_and_gap_laws(self):
        for z, k in product((F(101,100), F(7,4), 2, 3, F(3482,1000), F(3483,1000),
                             F(7,2), F(15,4), 4, F(401,100)), range(4)):
            case, cell = index_eight(k, ((1,0),(0,z)))
            delta = min(k,4-k)
            d = 64*z
            stages = case.comparison.canonical_flags()[1]
            self.assertEqual(tuple(map(len, stages)), ranks(cell))
            self.assertEqual(len(stages) == 2, min(16, 4*z+delta**2)**2 >= d)
            self.assertEqual(len(cell.facets), 6 if k else 4)
            t = 4*delta*(16-4*delta)
            self.assertEqual(4*cell.covering_squared, 16+4*z-F(t*(2*d-t),16*d))
            self.assertEqual(12*cell.mean_squared_error, 16+4*z-F(t*t,16*d))
            if len(stages) == 3:
                u = (4,0) if z > 4 else ((0,1,2,-1)[k],2)
                self.assertIn(stages[1][0], (u, tuple(-x for x in u)))

    def test_equal_graphs_and_unequal_geometric_actions(self):
        # The same action on the marked sublattice and on the quotient.
        for gram in (plane(3,-1,5).gram, plane(1,1,5).gram):
            self.assertEqual(ranks(planar_voronoi(Lattice("L", gram))), (0,1,2))
            good, t = product_diagram(gram, -1)
            bad, s = product_diagram(gram)
            self.assertEqual(edges(t), edges(s))
            for diagram, term in ((good,t), (bad,s)):
                c, o = diagram.C, diagram.O
                alt = o*(c("A")*c("P","L") + c("P")*c("L") + c("L","P")*c("B"))*o
                self.assertEqual(term, alt)
                self.assertTrue(diagram.verify_rewrite(term, alt))
            self.assertTrue(good.check_commutes(t) and bad.check_commutes(s))
            self.assertTrue(good.prove_paths(("A","P","L"), ("A","L")).verify(good))
            self.assertTrue(good.prove_paths(("P","L","B"), ("P","B")).verify(good))
            self.assertNotEqual(good.maps["P","L"], bad.maps["P","L"])
            self.assertEqual(good.maps["P","L"].is_isometric_isomorphism, gram[0][0] == 1)
            with self.assertRaises(ValueError):
                planar_voronoi(bad.nodes["P"]).transport(bad.maps["P","L"])
        a, b = index_eight(1)[1], index_eight(2)[1]
        self.assertEqual(ranks(a), ranks(b))
        self.assertNotEqual(a.covering_squared, b.covering_squared)
        with self.assertRaises(ValueError):
            a.transport(LatticeMap.identity(b.lattice))

    def test_unequal_covering_and_mean_equality_criteria(self):
        l = Lattice("layer", ((2,-1,0),(-1,2,1),(0,1,F(14,3))))
        self.assertEqual(canonical_small_filtration(l.gram).vertices, (0,2,3))
        q = prefix_quotient(l, 2, "line")
        self.assertEqual(q.lift, ((F(-1,3),),(F(-2,3),),(1,)))
        base = planar_voronoi(plane(2,-1,2))
        upper = base.covering_squared + orthogonal_radii(q.map.target).covering_squared
        self.assertEqual(upper, F(5,3))
        # Physical point (2/3,1/3) in the plane, halfway between the layers.
        self.assertEqual(closest_point(l,(F(1,2),0,F(1,2))).distance_squared, upper)

    def test_shell_reference(self):
        roots = scaled_d4_contacts()
        self.assertEqual(len(roots), 24)
        self.assertTrue(all(sum(x*x for x in r) == 2 and sum(r)%2 == 0 for r in roots))
        g = ((4,2,2,2),(2,4,0,0),(2,0,4,0),(2,0,0,4))
        self.assertEqual(coset_shell_counts(Lattice("D4",g), (0,)*4, 4), {0:1,4:24})


if __name__ == "__main__":
    unittest.main()
