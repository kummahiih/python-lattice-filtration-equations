"""Exact geometric operations on ordinary category terms.

Coordinates are immutable tuples of exact real SymPy expressions.
No strings are parsed, no connector is executed by a transformation,
and the upstream directed connection product is not redefined.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from category_equations import from_operator, EquationTerm, Identity, Zero, OperationsSet
from sympy import Expr, Float, Integer, Rational, Matrix, cos, sin, pi, simplify, trigsimp
from sympy import default_sort_key


def _scalar(value):
    if type(value) is int:
        value = Integer(value)
    elif isinstance(value, Fraction):
        value = Rational(int(value.numerator), int(value.denominator))
    if not isinstance(value, Expr) or value.has(Float):
        raise TypeError("expected an exact real scalar, not a string or float")
    if value.is_real is not True or value.is_finite is not True:
        raise ValueError("scalar must be provably real and finite")
    return value


def _normal(value):
    return trigsimp(simplify(value))


class Vector(tuple):
    """Exact coordinate label, ordered deterministically even with symbols."""

    def __new__(cls, coordinates):
        if isinstance(coordinates, (str, bytes)):
            raise TypeError("expected coordinates")
        values = tuple(_normal(_scalar(v)) for v in coordinates)
        if not values:
            raise ValueError("a vector must have positive dimension")
        return tuple.__new__(cls, values)

    def __lt__(self, other):
        if isinstance(other, Site):
            return True
        if isinstance(other, tuple):
            return tuple(map(default_sort_key, self)) < tuple(map(default_sort_key, other))
        return NotImplemented

    def __gt__(self, other):
        if isinstance(other, Site):
            return False
        if isinstance(other, tuple):
            return tuple(map(default_sort_key, self)) > tuple(map(default_sort_key, other))
        return NotImplemented


@dataclass(frozen=True)
class Site:
    """An immutable species/role label attached to an exact coordinate vector.

    Different labels at one position remain different category endpoints.
    """
    label: str
    coordinates: Vector

    def __post_init__(self):
        if not isinstance(self.label, str) or not self.label:
            raise ValueError("site label must be a nonempty string")
        object.__setattr__(self, "coordinates", Vector(self.coordinates))

    def __lt__(self, other):
        if isinstance(other, Site):
            return (self.label, self.coordinates) < (other.label, other.coordinates)
        if isinstance(other, tuple):
            return False
        return NotImplemented

    def __gt__(self, other):
        if isinstance(other, Site):
            return (self.label, self.coordinates) > (other.label, other.coordinates)
        if isinstance(other, tuple):
            return True
        return NotImplemented


def _coordinate(label):
    return label.coordinates if isinstance(label, Site) else Vector(label)


def _canonical_label(label):
    if isinstance(label, Site):
        return label
    if isinstance(label, tuple):
        return Vector(label)
    raise TypeError("geometric terms require coordinate tuples or labeled sites")


def _noop(source, sink):
    pass


def geometric_from_operator(dimension, operation=_noop):
    """Ordinary I, O, C with C validating exact coordinate labels."""
    if type(dimension) is not int or dimension < 1:
        raise ValueError("dimension must be a positive integer")
    I, O, ordinary_C = from_operator(operation)

    def C(*vectors):
        labels = []
        for v in vectors:
            if isinstance(v, Identity):
                if v.operator != operation:
                    raise ValueError("incompatible identity connector")
                labels.append(v)
            else:
                point = v if isinstance(v, Site) else Vector(v)
                if len(_coordinate(point)) != dimension:
                    raise ValueError("vector dimension does not match the factory")
                labels.append(point)
        return ordinary_C(*labels)

    return I, O, C


def generator_labels(term):
    """Distinct coordinate labels, including sites, in interfaces and edges."""
    if not isinstance(term, EquationTerm):
        raise TypeError("expected a category equation term")
    labels = set(term.sources) | set(term.sinks)
    for edge in term.operations:
        labels.update((edge.source, edge.sink))
    labels = {_canonical_label(v) for v in labels if not isinstance(v, Identity)}
    if len({len(_coordinate(v)) for v in labels}) > 1:
        raise ValueError("mixed ambient dimensions")
    return tuple(sorted(labels))


def generator_vectors(term):
    """Distinct coordinates, ignoring any species/role labels."""
    return tuple(sorted({_coordinate(v) for v in generator_labels(term)}))


def _plane_angle(angle, plane):
    angle = _normal(_scalar(angle))
    if not isinstance(plane, (tuple, list)) or len(plane) != 2:
        raise ValueError("plane must contain two one-based coordinate indices")
    i, j = plane
    if type(i) is not int or type(j) is not int or min(i, j) < 1 or i == j:
        raise ValueError("plane must contain distinct positive coordinate indices")
    if i > j:
        i, j, angle = j, i, -angle
    # Reduce known rational multiples of pi, without guessing symbolic periods.
    ratio = _normal(angle/pi)
    if ratio.is_Rational:
        angle = (ratio % 2)*pi
    return angle, (i, j)


def _map_vector(v, kind, parameter, plane=None):
    if kind == "s":
        return Vector(parameter*x for x in v)
    if kind == "l":
        return v
    if kind in ("d", "f"):
        if len(v) != len(parameter):
            raise ValueError("transformation vector dimension does not match term")
        if kind == "d":
            return Vector(x+y for x, y in zip(v, parameter))
        # Reflection in the hyperplane orthogonal to the given normal.
        q = 2*sum(x*y for x, y in zip(v, parameter))/sum(x*x for x in parameter)
        return Vector(x-q*y for x, y in zip(v, parameter))
    if kind != "t":
        raise ValueError("unknown geometric transformation")
    if max(plane) > len(v):
        raise ValueError("rotation plane exceeds ambient dimension")
    i, j = (k-1 for k in plane)
    c, d = cos(parameter), sin(parameter)
    out = list(v)
    out[i], out[j] = c*v[i]-d*v[j], d*v[i]+c*v[j]
    return Vector(out)


class TransformedTerm(EquationTerm):
    """An ordinary category term with a separately retained unary expression."""

    def __init__(self, operand, kind, parameter, plane=None):
        self.operand = operand
        self.kind = kind
        self.parameter = parameter
        self.plane = plane
        mapped = {}
        for label in generator_labels(operand):
            v = _map_vector(_coordinate(label), kind, parameter, plane)
            if kind == "l":
                mapped[label] = Site(parameter, v)
            elif isinstance(label, Site):
                mapped[label] = Site(label.label, v)
            else:
                mapped[label] = v

        def image(label):
            if isinstance(label, Identity):
                return label
            return mapped[_canonical_label(label)]

        operations = OperationsSet([], operator=operand.operator)
        for edge in operand.operations:
            operations.add_freezed_operation(image(edge.source), image(edge.sink))
        super().__init__(operator=operand.operator,
                         sources={image(v) for v in operand.sources},
                         sinks={image(v) for v in operand.sinks},
                         operations=operations)

    def is_identity(self):
        return False

    def is_zero(self):
        return False

    def needs_parenthesis_on_print(self):
        return False

    def __str__(self):
        if self.kind == "t":
            return f"t({self.operand}, {self.parameter}, plane={self.plane})"
        if self.kind == "l":
            return f"l({self.operand}, {self.parameter!r})"
        return f"{self.kind}({self.operand}, {self.parameter})"


def _transform(term, kind, parameter, plane=None):
    # Local import keeps the finite category operations independent of p().
    from .crystal import PeriodicCrystal
    if isinstance(term, PeriodicCrystal):
        return term._transformed(kind, parameter, plane)
    if isinstance(term, (Identity, Zero)):
        return term
    return TransformedTerm(term, kind, parameter, plane)


def t(term, angle, *, plane=(1, 2)):
    """Turn a term in the oriented one-based coordinate plane, in radians."""
    angle, plane = _plane_angle(angle, plane)
    return _transform(term, "t", angle, plane)


def s(term, factor):
    """Uniformly scale a term about the origin (zero and negative allowed)."""
    return _transform(term, "s", _normal(_scalar(factor)))


def d(term, displacement):
    """Translate a term by an exact vector, preserving labels and edges."""
    return _transform(term, "d", Vector(displacement))


def f(term, normal):
    """Reflect across the origin hyperplane with a provably nonzero normal."""
    normal = Vector(normal)
    if _normal(sum(x*x for x in normal)).is_zero is not False:
        raise ValueError("reflection normal must be provably nonzero")
    return _transform(term, "f", normal)


def l(term, label):
    """Set or overwrite the label on every geometric endpoint in a term."""
    if not isinstance(label, str) or not label:
        raise ValueError("site label must be a nonempty string")
    return _transform(term, "l", label)


def generator_gram(term):
    """Exact Gram indexed by generator_vectors(term), in that order.

    Coincident sites share one coordinate vector even when their labels
    differ. Distinct but linearly dependent vectors still get separate rows.
    """
    basis = generator_vectors(term)
    return Matrix(len(basis), len(basis),
                  lambda i, j: _normal(sum(x*y for x, y in zip(basis[i], basis[j]))))


class GeometricLattice:
    """Integral span of a certified independent finite set of geometric labels.

    This Euclidean interpretation is separate from the pair-feature metric.
    Redundant or undecidably independent sets are not silently reduced.
    """

    def __init__(self, term):
        self.term = term
        if any(isinstance(v, Site) for v in generator_labels(term)):
            raise ValueError("labeled motifs are not lattice bases; use p(motif, periods)")
        self.basis = generator_vectors(term)
        if not self.basis:
            raise ValueError("a nonempty geometric basis is required")
        gram = generator_gram(term)
        if _normal(gram.det()).is_zero is not False:
            raise ValueError("basis independence is not established")
        self.gram = gram.as_immutable()
        self.rank = len(self.basis)
        self.dimension = len(self.basis[0])

    @property
    def determinant(self):
        return _normal(self.gram.det())

    def point(self, coefficients):
        coefficients = tuple(coefficients)
        if len(coefficients) != self.rank or any(
                type(k) is not int and not isinstance(k, Integer) for k in coefficients):
            raise ValueError("expected one integer coefficient per basis vector")
        return Vector(sum(k*v[j] for k, v in zip(coefficients, self.basis))
                      for j in range(self.dimension))

    def points(self, radius, *, axes=None):
        """Finite coefficient-box sample, optionally projected to one-based axes."""
        if type(radius) is not int or radius < 0:
            raise ValueError("radius must be a nonnegative integer")
        if axes is not None:
            axes = tuple(axes)
            if (not axes or len(set(axes)) != len(axes) or
                    any(type(j) is not int or not 1 <= j <= self.dimension for j in axes)):
                raise ValueError("invalid projection axes")
        for coefficients in product(range(-radius, radius+1), repeat=self.rank):
            p = self.point(coefficients)
            yield p if axes is None else tuple(p[j-1] for j in axes)


def geometric_lattice(term):
    return GeometricLattice(term)
