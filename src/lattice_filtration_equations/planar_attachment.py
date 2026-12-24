"""CCXIX. Exact cells for a horizontal lattice and a translated next layer.

All points are in the input plane's coefficient chart. The final coordinate
of a covering witness is fractional height, before undoing the shear.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import product
from math import ceil, floor, lcm

from .filtration import _inner
from .planar_voronoi import (
    Bisector, PlanarCell, _apply, _cycle, _det, _dot, _exact, _intersections,
    _ordered, _point, _tensor, planar_voronoi,
)
from .quantization import NormalizedSecondMoment
from .transformations import Lattice, LatticeMap


def _sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def _mod(x):
    return x[0] % 1, x[1] % 1


def _scale(c, x):
    return c*x[0], c*x[1]


def _inputs(translation, spacing_squared):
    if not _point(translation) or not _exact(spacing_squared) or spacing_squared <= 0:
        raise ValueError("Expected an exact planar pair and positive squared spacing")
    return tuple(map(F, translation)), F(spacing_squared)


def _centers(plane, t):
    """The overlap is nonempty iff the displacement lies in 2V."""
    back = plane.chart.inverse().matrix
    shift = _apply(back, t)
    corners = [_apply(back, v) for v in plane.vertices]
    ranges = []
    for z, coords in zip(shift, zip(*corners)):
        ranges.append(range(ceil(2*min(coords)-z), floor(2*max(coords)-z)+1))
    for i, j in product(*ranges):
        u = _apply(plane.chart.matrix, (shift[0]+i, shift[1]+j))
        if all(_dot(f.normal, u) <= 2*f.bound for f in plane.bisectors):
            yield u


def _clip(vertices, normal, bound):
    """Intersect a positive cycle (also a point or segment) with one band side."""
    out = []
    for x, y in _cycle(vertices):
        a, b = _dot(normal, x)-bound, _dot(normal, y)-bound
        if a <= 0:
            out.append(x)
        if a*b < 0:
            out.append(_sub(x, _scale(a/(a-b), _sub(x, y))))
    points = tuple(dict.fromkeys(out))
    if not points:
        return ()
    start = points.index(min(points))
    return points[start:] + points[:start]


def _rows(plane, u):
    """The six planes twice, retaining both labels even at coincidence."""
    return plane.bisectors + tuple(
        replace(f, bound=f.bound+_dot(f.normal, u)) for f in plane.bisectors)


def _incidence(rows, vertices):
    return tuple(tuple(i for i, x in enumerate(vertices) if _dot(f.normal, x) == f.bound)
                 for f in rows)


def _square(vertices, normal, origin):
    # Here the shifted affine function has zero constant term. Signed
    # cones also work if the chosen origin is outside the polygon.
    tensor = _tensor(tuple(_sub(x, origin) for x in vertices))
    return _dot(normal, _apply(tensor, normal))


def _fan(vertices, normal, offset):
    """Replay by integrating an affine square on a vertex fan."""
    area = total = F(0)
    if vertices:
        a = vertices[0]
        for b, c in zip(vertices[1:], vertices[2:]):
            weight = F(_det(_sub(b, a), _sub(c, a)), 2)
            area += weight
            x, y, z = (_dot(normal, v)-offset for v in (a, b, c))
            total += weight*(x*x+y*y+z*z+x*y+y*z+z*x)/6
    return area, total


def _positive_cycle(vertices):
    if not vertices or vertices[0] != min(vertices) or len(set(vertices)) != len(vertices):
        return False
    return all(_det(_sub(b, a), _sub(x, a)) > 0
               for a, b in _cycle(vertices) for x in vertices if x != a and x != b)


@dataclass(frozen=True)
class Overlap:
    """V intersect (center + V), with incidence in plane.bisectors order twice."""

    center: tuple
    vertices: tuple
    incidence: tuple
    normal: tuple
    offset: F
    area: F
    integral_squared: F
    excess_squared: F

    def difference(self, x):
        """Squared distance to the lower layer minus that to the upper."""
        return _dot(self.normal, x)-self.offset

    def _exact_data(self):
        return (_point(self.center) and _point(self.normal)
                and type(self.vertices) is tuple and all(map(_point, self.vertices))
                and type(self.incidence) is tuple
                and all(type(row) is tuple and all(type(i) is int for i in row)
                        for row in self.incidence)
                and all(map(_exact, (self.offset, self.area, self.integral_squared,
                                     self.excess_squared))))


def _overlap(plane, u, h):
    rows = _rows(plane, u)
    vertices = plane.vertices
    for f in rows[6:]:
        vertices = _clip(vertices, f.normal, f.bound)
    normal = _scale(2, _apply(plane.lattice.gram, u))
    offset = _dot(normal, u)/2
    area = sum(_det(x, y) for x, y in _cycle(vertices))/2
    square = _square(vertices, normal, _scale(F(1, 2), u))
    excess = F(0)
    if max(_dot(normal, v) for v in vertices) > offset+h:
        # The two caps are exchanged by x -> u-x. On the positive cap
        # subtract H by moving the origin onto its cutting line.
        cap = _clip(vertices, _scale(-1, normal), -offset-h)
        excess = 2*_square(cap, normal, _scale((offset+h)/(2*offset), u))
    return Overlap(u, vertices, _incidence(rows, vertices), normal, offset,
                   area, square, excess)


def _candidates(piece, h):
    yield from piece.vertices
    for a, b in _cycle(piece.vertices):
        d, e = piece.difference(a), piece.difference(b)
        for level in (-h, h):
            if (d-level)*(e-level) < 0:
                yield _sub(a, _scale((d-level)/(d-e), _sub(a, b)))


def _maximum(plane, overlaps, h):
    scores = {}
    g = plane.lattice.gram
    for piece in overlaps:
        for x in _candidates(piece, h):
            s = max(F(0), min(F(1), (h-piece.difference(x))/(2*h)))
            y = _sub(x, piece.center)
            scores[(*x, s)] = min(_inner(g, x, x)+h*s*s, _inner(g, y, y)+h*(1-s)**2)
    radius = max(scores.values())
    return radius, tuple(sorted(k for k, v in scores.items() if v == radius))


def _check_piece(plane, piece, h, scores):
    """Independent half-plane intersections, including both clipping lines."""
    u, v = piece.center, piece.vertices
    g = plane.lattice.gram
    n, q = _scale(2, _apply(g, u)), _inner(g, u, u)
    rows = _rows(plane, u)
    # Parallel sides with the same normal can be tightened before solving.
    tight = tuple(min(pair, key=lambda f: f.bound) for pair in zip(rows[:6], rows[6:]))
    if (piece.normal != n or piece.offset != q or not _positive_cycle(v)
            or set(v) != _intersections(tight) or piece.incidence != _incidence(rows, v)
            or _fan(v, n, q) != (piece.area, piece.integral_squared)):
        return False
    points = set(v)
    excess = F(0)
    for sign in (-1, 1):
        m, k = _scale(sign, n), sign*q+h
        if any(_dot(m, x) > k for x in v):
            cap = _intersections((*tight, Bisector((), _scale(-1, m), -k, ())))
            points.update(cap)
            a = min(cap)
            # Sort by slope about the least point, with the vertical ray last.
            rest = sorted(cap-{a}, key=lambda x: (
                x[0] == a[0], (x[1]-a[1])/(x[0]-a[0]) if x[0] != a[0] else 0))
            excess += _fan((a, *rest), m, k)[1]
    if excess != piece.excess_squared:
        return False
    for x in points:
        y = _sub(x, u)
        a, b = _inner(g, x, x), _inner(g, y, y)
        if a-b > h:
            s, value = F(0), b+h
        elif b-a > h:
            s, value = F(1), a+h
        else:
            s = (b+h-a)/(2*h)
            value = (a+b)/2 + h/4 + (a-b)**2/(4*h)
        scores[(*x, s)] = value
    return True


@dataclass(frozen=True)
class PlanarAttachment:
    """Closed refinement, integral data and all extremizers in V × [0,1]."""

    plane: PlanarCell
    translation: tuple
    spacing_squared: F
    overlaps: tuple
    covering_squared: F
    witnesses: tuple

    @property
    def lattice(self):
        g, t = self.plane.lattice.gram, self.translation
        v = _apply(g, t)
        return Lattice("L", ((*g[0], v[0]), (*g[1], v[1]),
                             (*v, _dot(t, v)+self.spacing_squared)))

    @property
    def canonical(self):
        """Is the displayed two-step flag the entire canonical filtration?"""
        d = self.plane.lattice.det_squared
        return (self.plane.chart.source.gram[0][0]**2 >= d
                and self.spacing_squared**2 > d)

    @property
    def attachment_class(self):
        return _mod(self.translation)

    @property
    def order(self):
        return lcm(*(x.denominator for x in self.translation))

    @property
    def split(self):
        return self.order == 1

    @property
    def deep_holes(self):
        return tuple(sorted(set(map(_mod, self.plane.vertices))))

    @property
    def equality_classes(self):
        holes = self.deep_holes
        return tuple(sorted({_mod(_sub(x, y)) for x in holes for y in holes}))

    @property
    def crossing_threshold(self):
        return max(abs(p.difference(x)) for p in self.overlaps for x in p.vertices)

    @property
    def mean_deficit(self):
        total = sum(p.integral_squared-p.excess_squared for p in self.overlaps)
        return F(total, 4*self.spacing_squared)

    @property
    def mean_squared_error(self):
        return self.plane.mean_squared_error + F(self.spacing_squared, 12) - self.mean_deficit

    @property
    def covering_deficit(self):
        return self.plane.covering_squared + F(self.spacing_squared, 4) - self.covering_squared

    @property
    def normalized_second_moment(self):
        return NormalizedSecondMoment((self.mean_squared_error/3)**3/self.lattice.det_squared, 3)

    def verify(self, lattice, translation, spacing_squared):
        """Verify against the specified raw lift. Do not rerun reduction or clipping."""
        try:
            t, h = _inputs(translation, spacing_squared)
            if (type(self.plane) is not PlanarCell or not self.plane.verify(lattice)
                    or not _point(self.translation) or self.translation != t
                    or not _exact(self.spacing_squared) or self.spacing_squared != h
                    or not _exact(self.covering_squared) or type(self.overlaps) is not tuple
                    or any(type(p) is not Overlap or not p._exact_data() for p in self.overlaps)
                    or type(self.witnesses) is not tuple
                    or any(type(w) is not tuple or len(w) != 3 or not all(map(_exact, w))
                           for w in self.witnesses)):
                return False
            # In a reduced chart each coordinate in 2V has magnitude < 2.
            # Enumerate independently of the extrema used by the constructor.
            chart = self.plane.chart
            shift = _mod(_apply(chart.inverse().matrix, t))
            centers = []
            for i, j in product(range(-2, 2), repeat=2):
                u = _apply(chart.matrix, (i+shift[0], j+shift[1]))
                if all(_dot(f.normal, u) <= 2*f.bound for f in self.plane.facets):
                    centers.append(u)
            if tuple(p.center for p in self.overlaps) != tuple(sorted(centers)):
                return False
            scores = {}
            if not all(_check_piece(self.plane, p, h, scores) for p in self.overlaps):
                return False
            maximum = max(scores.values())
            return (sum(p.area for p in self.overlaps) == 1
                    and (self.crossing_threshold <= h or self.order == 2)
                    and self.covering_squared == maximum
                    and self.witnesses == tuple(sorted(w for w in scores if scores[w] == maximum))
                    and self.mean_deficit >= 0 and self.covering_deficit >= 0
                    and (self.mean_deficit == 0) == self.split
                    and (self.covering_deficit == 0) == (self.attachment_class in self.equality_classes))
        except (ValueError, TypeError, ArithmeticError, IndexError, AttributeError):
            return False

    def transport(self, arrow):
        """Push the marked extension through an integral plane isometry."""
        if (type(arrow) is not LatticeMap or not arrow.is_isometric_isomorphism
                or not self.verify(arrow.source, self.translation, self.spacing_squared)):
            raise ValueError("Expected a verified source and a typed plane isometry")
        plane = self.plane.transport(arrow)
        matrix = arrow.matrix
        moved = []
        for p in self.overlaps:
            u = _apply(matrix, p.center)
            v = _ordered(p.vertices, matrix)
            moved.append(replace(p, center=u, vertices=v,
                                 normal=_scale(2, _apply(arrow.target.gram, u)),
                                 incidence=_incidence(_rows(plane, u), v)))
        t = _apply(matrix, self.translation)
        witnesses = tuple(sorted((*_apply(matrix, w[:2]), w[2]) for w in self.witnesses))
        result = replace(self, plane=plane, translation=t, witnesses=witnesses,
                         overlaps=tuple(sorted(moved, key=lambda p: p.center)))
        if not result.verify(arrow.target, t, self.spacing_squared):
            raise ArithmeticError("Invalid transported attachment")
        return result


def planar_attachment(plane, translation, spacing_squared):
    """Build the certificate whenever layers 0 and 1 suffice on the whole slab.

    Noncanonical marked planes are allowed for comparisons. The canonical
    property checks the semistability and strict slope hypotheses separately.
    """
    t, h = _inputs(translation, spacing_squared)
    cell = planar_voronoi(plane)
    pieces = tuple(_overlap(cell, u, h) for u in sorted(_centers(cell, t)))
    if _mod(_scale(2, t)) != (0, 0) and any(p.excess_squared for p in pieces):
        raise ValueError("An omitted layer wins somewhere on the slab")
    radius, witnesses = _maximum(cell, pieces, h)
    result = PlanarAttachment(cell, t, h, pieces, radius, witnesses)
    if not result.verify(plane, t, h):
        raise ArithmeticError("Attachment certificate failed")
    return result
