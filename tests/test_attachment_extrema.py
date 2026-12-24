"""CCXIX. Verify one entire symmetry chamber of the triangular torus."""
import unittest
from fractions import Fraction as F

from sympy import Matrix, Poly, Rational, expand, symbols

from lattice_filtration_equations.euclidean_minima import closest_point
from lattice_filtration_equations.planar_attachment import planar_attachment
from lattice_filtration_equations.transformations import Lattice


# In cyclic order: first, sum, second, then their opposites.
NORMALS = ((2, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2))
# Each pair of indices specifies the intersection of two supporting lines.
# Add six for a translated line. These are the cycles in the chapter.
CYCLES = {
    (-1, -1): ((4, 8), (4, 5), (5, 7), (7, 8)),
    (-1, 0): ((3, 4), (4, 11), (6, 11), (6, 7), (2, 7), (2, 3)),
    (0, 0): ((9, 10), (5, 10), (0, 5), (0, 1), (1, 8), (8, 9)),
    (0, 1): ((2, 10), (10, 11), (1, 11), (1, 2)),
}
GRAM = ((2, -1), (-1, 2))


class TriangularExtrema(unittest.TestCase):
    def test_entire_chamber(self):
        a, b, c = symbols("a b c")
        d = a+b+c
        # Homogeneous barycentric coordinates, all nonnegative.
        shift = Matrix([b/2+c/3, -c/3])
        g = Matrix(GRAM)
        area = energy = 0

        def nonnegative(expr):
            self.assertTrue(all(k >= 0 for k in Poly(expr, a, b, c).coeffs()), expr)

        half_values = set()
        for n, cycle in CYCLES.items():
            center = shift+d*Matrix(n)
            sides = [(Matrix(r), d) for r in NORMALS]
            sides += [(r, d+r.dot(center)) for r, _ in sides]
            points = []
            for i, j in cycle:
                (r, h), (s, k) = sides[i], sides[j]
                x = Matrix.hstack(r, s).T.inv()*Matrix([h, k])
                for normal, bound in sides:
                    nonnegative(bound-normal.dot(x))
                points.append(x)
                left, right = (v.dot(g*v) for v in (x, x-center))
                half_values.add(tuple(sorted(expr.subs({a: 0, b: 1, c: 0})
                                             for expr in (left, right))))
            for x, y in zip(points, points[1:]+points[:1]):
                for z in points:
                    nonnegative(Matrix.hstack(y-x, z-x).det())
                u, v = x-center/2, y-center/2
                weight = Matrix.hstack(u, v).det()
                nonnegative(weight)
                area += weight/2
                e, f = 2*u.dot(g*center), 2*v.dot(g*center)
                energy += weight*(e*e+e*f+f*f)/12
        self.assertEqual(expand(area-d**2), 0)
        self.assertEqual(half_values, {(Rational(1, 2),)*2, (Rational(1, 6), Rational(2, 3))})
        gap = (16*a**4+64*a**3*(b+c)+a*a*(36*b*b+72*b*c+16*c*c)
               + 4*a*b*(b+c)*(b+2*c)+b*b*(b+2*c)**2)
        nonnegative(gap)
        self.assertEqual(expand(16*d**6-216*energy-d*d*gap), 0)
        # Compare the symbolic expansion with the independent clipping code.
        for weights in ((1, 2, 5), (0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 0, 1)):
            values = dict(zip((a, b, c), weights))
            t = tuple(F(x.subs(values))/sum(weights) for x in shift)
            case = planar_attachment(Lattice("A", GRAM), t, 4)
            self.assertEqual(16*case.mean_deficit, F(energy.subs(values))/sum(weights)**6)

    def test_exceptional_midpoint_beyond_two_layers(self):
        # For this class the only possible product maximizer modulo the
        # lattice is (1/2,0,1/2) in the full basis.
        for h in (F(1, 4), F(1, 3), F(1, 2)):
            full = Lattice("L", ((2, -1, 0), (-1, 2, 1), (0, 1, h+F(2, 3))))
            hit = closest_point(full, (F(1, 2), 0, F(1, 2)))
            self.assertEqual(hit.distance_squared, min(9*h/4, F(2, 3)+h/4))
            with self.assertRaises(ValueError):
                planar_attachment(Lattice("A", GRAM), (F(1, 3), F(2, 3)), h)


if __name__ == "__main__":
    unittest.main()
