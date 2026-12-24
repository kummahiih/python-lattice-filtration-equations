"""CCXIX. Direct three-dimensional bisectors, pyramids and planar polynomials."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, isqrt, lcm

from sympy import Matrix, Poly, symbols

from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
from lattice_filtration_equations.euclidean_minima import closest_point
from lattice_filtration_equations.planar_attachment import planar_attachment
from lattice_filtration_equations.transformations import Lattice, prefix_quotient


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def quadratic(gram, x):
    return dot(x, (dot(row, x) for row in gram))


def bounded_planes(gram):
    """Clear denominators and retain every possible cutting or touching plane.

    For Q(v) > trace, round v/2 to u independently either way on the odd
    coordinates. The average pairing of u with w = v-u is
    (Q(v) - sum of the odd-position diagonal entries)/4 > 0.
    For some choice both norms are strictly smaller than Q(v), and adding
    their inequalities gives strict slack for v. Induct on the integer norm.
    Dual Cauchy gives v_i² <= trace * (G^-1)_ii for all remaining vectors.
    """
    scale = lcm(*(x.denominator for row in gram for x in row))
    g = tuple(tuple(int(scale*x) for x in row) for row in gram)
    trace = sum(g[i][i] for i in range(3))
    inverse = Matrix(g).inv()
    bounds = [isqrt(int(trace*inverse[i, i])) for i in range(3)]
    rows = {}
    for v in product(*(range(-r, r+1) for r in bounds)):
        q = quadratic(g, v)
        if 0 < q <= trace:
            rows[v] = (*[2*dot(row, v) for row in g], q)
    return rows


def det(a, b, c):
    return (a[0]*(b[1]*c[2] - b[2]*c[1]) - a[1]*(b[0]*c[2] - b[2]*c[0])
            + a[2]*(b[0]*c[1] - b[1]*c[0]))


def intersect(rows):
    """Cramer's rule with integer feasibility tests, before making Fractions."""
    vertices = set()
    for triple in combinations(rows, 3):
        a, b, c, r = zip(*triple)
        d = det(a, b, c)
        if not d:
            continue
        x, y, z = det(r, b, c), det(a, r, c), det(a, b, r)
        if d < 0:
            x, y, z, d = -x, -y, -z, -d
        if all(i*x + j*y + k*z <= d*q for i, j, k, q in rows):
            vertices.add((F(x, d), F(y, d), F(z, d)))
    return vertices


def facets_of(rows, vertices):
    faces = {}
    for v, row in rows.items():
        tight = [p for p in vertices if dot(row[:3], p) == row[3]]
        if len(tight) < 3:
            continue
        # Drop a coordinate with nonzero coefficient. Projection is injective
        # on this plane. Three extreme points cannot be collinear, so sorting
        # rays from the leftmost bottom point gives the whole cyclic order.
        k = next(i for i in range(3) if row[i])
        i, j = (k+1) % 3, (k+2) % 3
        a = min(tight, key=lambda p: (p[i], p[j]))
        tight.remove(a)
        faces[v] = (a, *sorted(tight, key=lambda p: (
            p[i] == a[i], (p[j]-a[j])/(p[i]-a[i]) if p[i] != a[i] else 0)))
    return faces


def integrate_cell(gram, faces):
    """Cone each triangulated face to zero and require total volume one."""
    volume = moment = F(0)
    for face in faces.values():
        a = face[0]
        for b, c in zip(face[1:], face[2:]):
            weight = abs(det(a, b, c))/6
            # Barycentric products on a tetrahedron average to 1/20
            # off the diagonal and 2/20 on it.
            total = tuple(map(sum, zip(a, b, c)))
            volume += weight
            moment += weight*sum(quadratic(gram, p) for p in (a, b, c, total))/20
    if volume != 1:
        raise ValueError("Incomplete face decomposition")
    return volume, moment


def positive_square(values):
    """Integrate the positive part squared on a unit coordinate triangle."""
    lo, mid, hi = sorted(values)
    if lo == hi:
        return max(F(0), lo)**2 / 2

    def cube(u, v):
        # Integral on a unit interval of the positive cube of the affine
        # interpolant, including an edge on which the value is constant.
        if u == v:
            return max(F(0), u)**3
        return (max(F(0), v)**4 - max(F(0), u)**4) / (4*(v-u))

    # Slice parallel to the lo-hi side. Integrating across one slice gives
    # a difference of two positive cubes divided by 3(hi-lo).
    return (cube(mid, hi) - cube(lo, mid)) / (3*(hi-lo))


def polynomial_integrals(gram, center, vertices, h):
    """Pull back both squared norms separately before polynomial integration."""
    area = correction = excess = F(0)
    s, t = symbols("s t")
    anchor = Matrix(vertices[-1])
    for u, v in zip(vertices[:-2], vertices[1:-1]):
        frame = Matrix.hstack(Matrix(u)-anchor, Matrix(v)-anchor)
        weight = F(frame.det())
        x = anchor + frame * Matrix([s, t])
        y = x - Matrix(center)
        difference = Poly(quadratic(gram, x) - quadratic(gram, y), s, t)
        area += weight/2
        values = [quadratic(gram, p) - quadratic(gram, tuple(a-b for a, b in zip(p, center)))
                  for p in (vertices[-1], u, v)]
        for sign in (-1, 1):
            excess += weight*positive_square(sign*d-h for d in values)
        # Integral of s^i t^j over the standard triangle is i! j!/(i+j+2)!.
        for (i, j), coefficient in (difference**2).terms():
            correction += weight*F(coefficient)*factorial(i)*factorial(j)/factorial(i+j+2)
    return area, correction, excess


SQUARE = ((1, 0), (0, 1))
TRIANGLE = ((2, -1), (-1, 2))
SKEW = ((5, -2), (-2, F(11, 2)))


class AttachmentReferenceTests(unittest.TestCase):
    def test_triangular_extension(self):
        # Start from the given ternary form, independently of the layer model.
        g = ((2, -1, 0), (-1, 2, 1), (0, 1, F(14, 3)))
        lattice = Lattice("L", g)
        self.assertEqual(canonical_small_filtration(g).vertices, (0, 2, 3))
        q = prefix_quotient(lattice, 2, "line")
        self.assertEqual(q.lift, ((F(-1, 3),), (F(-2, 3),), (1,)))
        self.assertEqual(q.map.target.gram, ((4,),))
        rows = bounded_planes(g)
        vertices = intersect(rows.values())
        faces = facets_of(rows, vertices)
        self.assertEqual((len(rows), len(vertices), len(faces)), (42, 14, 12))
        self.assertEqual({len(f) for f in faces.values()}, {4})
        positive = {(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (0, -1, 1), (-1, -1, 1)}
        self.assertEqual(set(faces), positive | {tuple(-x for x in v) for v in positive})
        self.assertEqual(sorted(quadratic(g, p) for p in vertices),
                         [F(49, 36)]*8 + [F(5, 3)]*6)
        for p in vertices:
            hit = closest_point(lattice, p)
            self.assertEqual(hit.distance_squared, quadratic(g, p))
            self.assertEqual(hit.multiplicity, 1 + sum(
                dot(row[:3], p) == row[3] for row in rows.values()))
        self.assertEqual(integrate_cell(g, faces), (1, F(131, 216)))
        self.assertEqual(intersect([rows[v] for v in faces]), vertices)
        for omitted in faces:
            rest = {v: f for v, f in faces.items() if v != omitted}
            with self.assertRaises(ValueError):
                integrate_cell(g, rest)
            self.assertTrue(intersect([rows[v] for v in rest]) - vertices)

        # Swap the plane coordinates and change the integral lift. Check
        # transport of complete facet incidences in the new ternary chart.
        basis = Matrix([[0, 1, 0], [1, 0, -1], [0, 0, 1]])
        other = basis.T * Matrix(g) * basis
        rows = bounded_planes(tuple(tuple(map(F, row)) for row in other.tolist()))
        other_faces = facets_of(rows, intersect(rows.values()))

        def push(v):
            return v[1], v[0]-v[2], v[2]

        self.assertEqual({push(v): set(map(push, f)) for v, f in other_faces.items()},
                         {v: set(f) for v, f in faces.items()})

        product_gram = ((2, -1, 0), (-1, 2, 0), (0, 0, 4))
        rows = bounded_planes(product_gram)
        vertices = intersect(rows.values())
        self.assertEqual(max(quadratic(product_gram, p) for p in vertices), F(5, 3))
        self.assertEqual(integrate_cell(product_gram, facets_of(rows, vertices)),
                         (1, F(11, 18)))

    def test_short_spacing_controls(self):
        # Direct 3D calculations remain valid when a crossing leaves [0,1]
        # or even a nonadjacent layer is strictly better.
        plane = Lattice("A", SQUARE)
        for t, h, radius, mean in (
                (F(1, 2), F(1, 4), F(1, 2), F(1, 6)),
                (F(1, 3), F(2, 9), F(1, 2), F(1, 6)),
                (F(1, 2), F(1, 8), F(25, 64), F(9, 64)),
                (F(1, 3), F(1, 10), F(57863, 145800), F(61207, 437400))):
            g = ((1, 0, t), (0, 1, 0), (t, 0, h+t*t))
            rows = bounded_planes(g)
            vertices = intersect(rows.values())
            self.assertEqual(max(quadratic(g, p) for p in vertices), radius)
            self.assertEqual(integrate_cell(g, facets_of(rows, vertices)), (1, mean))
            if t == F(1, 3) and h == F(1, 10):
                with self.assertRaises(ValueError):
                    planar_attachment(plane, (t, 0), h)
            else:
                cell = planar_attachment(plane, (t, 0), h)
                self.assertEqual((cell.covering_squared, cell.mean_squared_error),
                                 (radius, mean))
                self.assertEqual({(x-s*t, y, s) for x, y, s in cell.witnesses},
                                 {p for p in vertices if p[2] >= 0 and quadratic(g, p) == radius})
                self.check_integrals(cell)
        g = ((1, 0, F(1, 3)), (0, 1, 0), (F(1, 3), 0, F(19, 90)))
        hit = closest_point(Lattice("short", g), (F(-1, 3), 0, 0))
        self.assertEqual((hit.distance_squared, hit.point, hit.multiplicity),
                         (F(1, 10), (0, 0, -1), 1))

    def check_integrals(self, cell):
        gram = cell.plane.lattice.gram
        for piece in cell.overlaps:
            predicted = polynomial_integrals(gram, piece.center, piece.vertices, cell.spacing_squared)
            self.assertEqual(predicted, (piece.area, piece.integral_squared, piece.excess_squared))

    def check_model(self, gram, t, h):
        plane = Lattice("A", gram)
        cell = planar_attachment(plane, t, h)
        basis = Matrix([[1, 0, t[0]], [0, 1, t[1]], [0, 0, 1]])
        g = basis.T * Matrix.diag(Matrix(gram), h) * basis
        g = tuple(tuple(map(F, row)) for row in g.tolist())
        self.assertEqual(cell.lattice.gram, g)
        rows = bounded_planes(g)
        vertices = intersect(rows.values())
        radius = max(quadratic(g, p) for p in vertices)
        _, mean = integrate_cell(g, facets_of(rows, vertices))
        self.assertEqual((cell.covering_squared, cell.mean_squared_error), (radius, mean))
        self.assertEqual(cell.normalized_second_moment.radicand, mean**3/(27*F(Matrix(g).det())))
        self.assertEqual(cell.normalized_second_moment.degree, 3)
        upper = {p for p in vertices if 0 <= p[2] <= 1 and quadratic(g, p) == radius}
        self.assertEqual({(x-s*t[0], y-s*t[1], s) for x, y, s in cell.witnesses}, upper)
        self.assertTrue(upper)
        self.check_integrals(cell)
        incomplete = replace(cell.plane, bisectors=cell.plane.bisectors[:-1])
        self.assertFalse(replace(cell, plane=incomplete).verify(plane, t, h))

    def test_small_torsion_grid(self):
        for gram in (SQUARE, TRIANGLE):
            for d in (2, 3):
                for i, j in product(range(d), repeat=2):
                    with self.subTest(gram=gram, d=d, i=i, j=j):
                        self.check_model(gram, (F(i, d), F(j, d)), 2)
        self.check_model(TRIANGLE, (F(1, 3), F(2, 3)), 4)
        self.check_model(((1, 0), (0, 2)), (F(-1, 4), F(1, 2)), 3)
        self.check_model(SKEW, (F(1, 5), F(-2, 5)), 6)

    def test_clipped_hexagons(self):
        # Both have positive excess, with interior and endpoint maxima respectively.
        self.check_model(TRIANGLE, (F(1, 2), F(1, 2)), F(1, 3))
        self.check_model(SKEW, (0, F(1, 2)), 1)


if __name__ == "__main__":
    unittest.main()
