"""CCXVIII. Exact Voronoi certificates in the input lattice's coefficient chart."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import lcm

from .advanced_examples import matmul, transpose
from .dual_examples import determinant
from .filtration import _gauss, _inner
from .quantization import NormalizedSecondMoment
from .transformations import Lattice, LatticeMap, change_basis


def _dot(x, y):
    return x[0]*y[0] + x[1]*y[1]


def _det(x, y):
    return x[0]*y[1] - x[1]*y[0]


def _apply(matrix, x):
    return tuple(_dot(row, x) for row in matrix)


def _neg(x):
    return -x[0], -x[1]


def _cycle(vertices):
    return zip(vertices, vertices[1:] + vertices[:1])


def _ordered(vertices, matrix):
    """Transport a positive cycle, then start at the least vertex."""
    points = tuple(_apply(matrix, x) for x in vertices)
    if determinant(matrix) < 0:
        points = points[::-1]
    i = points.index(min(points))
    return points[i:] + points[:i]


def _exact(value):
    return (type(value) is int or
            (type(value) is F and type(value.numerator) is type(value.denominator) is int))


def _point(x):
    return type(x) is tuple and len(x) == 2 and all(map(_exact, x))


@dataclass(frozen=True)
class Bisector:
    """The inequality normal · x ≤ bound and indices of ALL tight vertices."""

    vector: tuple
    normal: tuple
    bound: F
    incidence: tuple

    @property
    def active(self):
        return len(self.incidence) == 2

    def _exact_data(self):
        return (_point(self.vector) and all(type(i) is int for i in self.vector)
                and _point(self.normal) and _exact(self.bound)
                and type(self.incidence) is tuple and all(type(i) is int for i in self.incidence))


def _vectors(chart):
    u, v = (tuple(map(int, col)) for col in transpose(chart.matrix))
    positive = u, (u[0]+v[0], u[1]+v[1]), v
    return positive + tuple(map(_neg, positive))


def _bisectors(chart, vertices):
    rows = []
    for w in _vectors(chart):
        normal = tuple(2*t for t in _apply(chart.target.gram, w))
        bound = _dot(normal, w)/2
        incidence = tuple(i for i, x in enumerate(vertices) if _dot(normal, x) == bound)
        rows.append(Bisector(w, normal, bound, incidence))
    return tuple(rows)


def _intersections(rows):
    """Verifier only. Solve every nonsingular pair in the original chart."""
    result = set()
    for f, g in combinations(rows, 2):
        d = _det(f.normal, g.normal)
        if d:
            h, k = map(F, f.normal)
            m, n = map(F, g.normal)
            x = ((f.bound*n-k*g.bound)/d, (h*g.bound-f.bound*m)/d)
            if all(_dot(row.normal, x) <= row.bound for row in rows):
                result.add(x)
    return result


def _tensor(vertices):
    """Integrate xxᵀ over the origin fan (coordinate area one)."""
    def entry(i, j):
        return sum(_det(x, y) * (2*x[i]*x[j] + x[i]*y[j] + y[i]*x[j] + 2*y[i]*y[j])
                   for x, y in _cycle(vertices))/24
    return tuple(tuple(entry(i, j) for j in range(2)) for i in range(2))


def _quadrature(vertices):
    """Independent vertex fan. The three edge midpoints integrate quadratics."""
    a = vertices[0]
    area = F(0)
    moment = [[F(0), F(0)], [F(0), F(0)]]
    for b, c in zip(vertices[1:], vertices[2:]):
        weight = F(_det(a, b) + _det(b, c) + _det(c, a), 2)
        area += weight
        for x, y in ((a, b), (b, c), (c, a)):
            for i in range(2):
                for j in range(2):
                    moment[i][j] += weight*(x[i]+y[i])*(x[j]+y[j])/12
    return area, tuple(map(tuple, moment))


@dataclass(frozen=True)
class PlanarCell:
    """Ordered input-chart polygon. The typed chart goes from reduced to input."""

    chart: LatticeMap
    vertices: tuple
    bisectors: tuple
    coordinate_area: F
    covering_squared: F
    second_moment: tuple

    @property
    def lattice(self):
        return self.chart.target

    @property
    def facets(self):
        return tuple(f for f in self.bisectors if f.active)

    @property
    def relevant_vectors(self):
        return tuple(f.vector for f in self.facets)

    @property
    def conorms(self):
        """Increasing order, including the zero of a rectangle."""
        (a, b), (_, c) = self.chart.source.gram
        return -b, a+b, c+b

    @property
    def packing_squared(self):
        return self.chart.source.gram[0][0]/4

    @property
    def mean_squared_error(self):
        return sum(_dot(row, m) for row, m in zip(self.lattice.gram, self.second_moment))

    @property
    def euclidean_integral_squared(self):
        """Square of the Euclidean integral of Q (not an integral of Q²)."""
        return self.lattice.det_squared * self.mean_squared_error**2

    @property
    def normalized_second_moment(self):
        return NormalizedSecondMoment(self.mean_squared_error**2/(4*self.lattice.det_squared), 2)

    def verify(self, lattice):
        """Replay against a specified input, without reduction or vertex formulas."""
        try:
            if (type(lattice) is not Lattice or lattice.rank != 2
                    or type(self.chart) is not LatticeMap or self.lattice != lattice
                    or not self.chart.is_isometric_isomorphism):
                return False
            (a, b), (_, c) = self.chart.source.gram
            if not (0 <= -2*b <= a <= c):
                return False
            v, rows, m = self.vertices, self.bisectors, self.second_moment
            n = 6 if b else 4
            if (type(v) is not tuple or len(v) != n or not all(map(_point, v))
                    or type(rows) is not tuple or len(rows) != 6
                    or any(type(f) is not Bisector or not f._exact_data() for f in rows)
                    or type(m) is not tuple or len(m) != 2 or not all(map(_point, m))
                    or not _exact(self.coordinate_area) or not _exact(self.covering_squared)):
                return False
            if (rows != _bisectors(self.chart, v) or v[0] != min(v)
                    or len(set(v)) != n or set(v) != _intersections(rows)):
                return False
            # A simple positive cycle must visit each exposed edge exactly once.
            adjacent = {tuple(sorted((i, (i+1) % n))) for i in range(n)}
            if (len(self.facets) != n or {f.incidence for f in self.facets} != adjacent
                    or any(_det(x, y) <= 0 for x, y in _cycle(v))):
                return False
            area, moment = _quadrature(v)
            r, p, q = self.conorms
            s, correction = p+q+r, p*q*r/lattice.det_squared
            return (area == self.coordinate_area == 1 and m == moment
                    and all(_inner(lattice.gram, x, x) == self.covering_squared for x in v)
                    and 4*self.covering_squared == s-correction
                    and 12*self.mean_squared_error == s+correction)
        except (ValueError, TypeError, ArithmeticError, IndexError, AttributeError):
            return False

    def transport(self, arrow):
        """Push the certificate forward through a specified integral isometry."""
        if (type(arrow) is not LatticeMap or not self.verify(arrow.source)
                or not arrow.is_isometric_isomorphism):
            raise ValueError("Expected a verified source cell and a typed lattice isometry")
        chart = self.chart.then(arrow)
        vertices = _ordered(self.vertices, arrow.matrix)
        tensor = matmul(arrow.matrix, matmul(self.second_moment, transpose(arrow.matrix)))
        result = PlanarCell(chart, vertices, _bisectors(chart, vertices),
                            self.coordinate_area, self.covering_squared, tensor)
        if not result.verify(arrow.target):
            raise ArithmeticError("Transported planar certificate failed")
        return result


def planar_voronoi(lattice):
    """Construct a complete cell for a typed rational rank-two lattice."""
    if type(lattice) is not Lattice or lattice.rank != 2:
        raise ValueError("Expected a rank-two Euclidean lattice")
    g = lattice.gram
    scale = lcm(*(x.denominator for row in g for x in row))
    u, v = _gauss(tuple(tuple(int(x*scale) for x in row) for row in g))
    if _inner(g, u, v) > 0:
        v = _neg(v)
    chart = change_basis(lattice, transpose((u, v)), lattice.name + "_red")
    (a, b), (_, c) = chart.source.gram
    t = 2*lattice.det_squared
    h, k = c*(a+b)/t, a*(c+b)/t
    # At b = 0 the middle two vertices coalesce, as do their opposites.
    half = ((h, -k), (1-h, k)) + (((h, 1-k),) if b else ())
    vertices = _ordered(half + tuple(map(_neg, half)), chart.matrix)
    area = sum(_det(x, y) for x, y in _cycle(vertices))/2
    radius = max(_inner(g, x, x) for x in vertices)
    result = PlanarCell(chart, vertices, _bisectors(chart, vertices), area, radius,
                        _tensor(vertices))
    if not result.verify(lattice):
        raise ArithmeticError("Planar certificate failed")
    return result
