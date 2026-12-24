"""CCXVIII. Recover cells without reduction and integrate by vertical slices."""
import unittest
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, lcm

from sympy import Matrix, integrate, symbols

from lattice_filtration_equations.planar_voronoi import planar_voronoi
from lattice_filtration_equations.transformations import Lattice


def bounded_planes(a, b, c):
    """Return all possible cutting or touching planes, using integer normals."""
    d = a*c - b*b
    # In y = Gx the two coordinate pairs give |2y| <= (a,c).
    # Maximize 4 Q(x) = 4 y^t G^-1 y over the four box corners.
    # Call the maximum bound/d. By Cauchy, Q(v) > bound/d cannot
    # even touch the box, and v_i² <= Q(v) (G^-1)_ii bounds the rest.
    bound = a*c*(a+c+2*abs(b))
    k, h = isqrt(bound*c//(d*d)), isqrt(bound*a//(d*d))
    planes = {}
    for m, n in product(range(-k, k+1), range(-h, h+1)):
        q = a*m*m + 2*b*m*n + c*n*n
        if 0 < d*q <= bound:
            planes[m, n] = (2*(a*m+b*n), 2*(b*m+c*n), q)
    return planes


def intersect(planes):
    points = set()
    for (a, b, c), (d, e, f) in combinations(planes.values(), 2):
        den = a*e - b*d
        if not den:
            continue
        x, y = c*e-b*f, a*f-c*d
        if den < 0:
            den, x, y = -den, -x, -y
        if all(i*x + j*y <= den*q for i, j, q in planes.values()):
            points.add((F(x, den), F(y, den)))
    # Sort rays from the leftmost bottom corner, with the vertical ray last.
    u, v = min(points)
    points.remove((u, v))
    return ((u, v), *sorted(points, key=lambda p: (
        p[0] == u, (p[1]-v)/(p[0]-u) if p[0] != u else 0)))


def slice_integrals(vertices, planes):
    """Integrate 1, x², xy and y² directly from the bounding inequalities."""
    def section(x):
        lo = max((q-i*x)/j for i, j, q in planes.values() if j < 0)
        hi = min((q-i*x)/j for i, j, q in planes.values() if j > 0)
        return hi-lo, x*x*(hi-lo), x*(hi**2-lo**2)/2, (hi**3-lo**3)/3

    cuts = sorted({x for x, _ in vertices})
    totals = [F(0)]*4
    for left, right in zip(cuts, cuts[1:]):
        # Both endpoints of the vertical slice vary affinely on this
        # slab. The integrands are cubics or lower, so Simpson is exact.
        values = zip(section(left), section((left+right)/2), section(right))
        for i, (a, b, c) in enumerate(values):
            totals[i] += (right-left)*(a+4*b+c)/6
    return totals


class PlanarReferenceTests(unittest.TestCase):
    def check_form(self, a, b, c):
        lattice = Lattice("plane", ((a, b), (b, c)))
        cell = planar_voronoi(lattice)
        self.assertTrue(cell.verify(lattice))
        scale = lcm(a.denominator, b.denominator, c.denominator)
        planes = bounded_planes(*(int(z*scale) for z in (a, b, c)))
        vertices = intersect(planes)
        self.assertEqual(cell.vertices, vertices)
        tight = {w: tuple(k for k, (x, y) in enumerate(vertices) if i*x+j*y == q)
                 for w, (i, j, q) in planes.items()}
        facets = {w: indices for w, indices in tight.items() if len(indices) >= 2}
        self.assertEqual({f.vector: f.incidence for f in cell.facets}, facets)
        self.assertEqual(len(cell.facets), len(facets))
        for row in cell.bisectors:
            self.assertEqual(row.incidence, tight[row.vector])
            self.assertEqual(tuple(scale*z for z in (*row.normal, row.bound)),
                             planes[row.vector])
        shortest = min(q for _, _, q in planes.values())
        self.assertEqual(4*cell.packing_squared, F(shortest, scale))
        radii = {a*x*x + 2*b*x*y + c*y*y for x, y in vertices}
        self.assertEqual(radii, {cell.covering_squared})
        area, xx, xy, yy = slice_integrals(vertices, planes)
        self.assertEqual(area, 1)
        self.assertEqual(cell.coordinate_area, area)
        self.assertEqual(cell.second_moment, ((xx, xy), (xy, yy)))
        mean = a*xx + 2*b*xy + c*yy
        det = a*c - b*b
        self.assertEqual(cell.mean_squared_error, mean)
        self.assertEqual(cell.euclidean_integral_squared, det*mean**2)
        moment = cell.normalized_second_moment
        self.assertEqual((moment.degree, moment.radicand), (2, mean**2/(4*det)))

    def test_all_small_half_integral_forms(self):
        for a, b, c in product(range(1, 5), range(-3, 4), range(1, 5)):
            if a*c > b*b:
                with self.subTest(a=a, b=b, c=c):
                    self.check_form(F(a, 2), F(b, 2), F(c, 2))
        self.check_form(F(3, 2), F(5, 7), F(8, 9))
        self.check_form(F(1), F(-2), F(5))

    def test_polynomial_integral_from_another_corner(self):
        s, t = symbols("s t")
        for a, b, c in ((1, 1, 2), (2, -1, 2), (F(3, 2), F(5, 7), F(8, 9))):
            gram = Matrix([[a, b], [b, c]])
            cell = planar_voronoi(Lattice("plane", ((a, b), (b, c))))
            vertices = cell.vertices[1:] + cell.vertices[:1]
            origin = Matrix(vertices[0])
            total = F(0)
            for v, w in zip(vertices[1:], vertices[2:]):
                frame = Matrix.hstack(Matrix(v)-origin, Matrix(w)-origin)
                self.assertGreater(frame.det(), 0)
                x = origin + frame * Matrix([s, t])
                q = (x.T * gram * x)[0]
                total += F(frame.det()*integrate(q, (t, 0, 1-s), (s, 0, 1)))
            self.assertEqual(total, cell.mean_squared_error)


if __name__ == "__main__":
    unittest.main()
