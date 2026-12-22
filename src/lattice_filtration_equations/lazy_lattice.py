"""Lazy metrics from ordinary category incidence terms and symbolic group sizes.

The input graph has one stored edge per generator/group membership, not
one per generator/destination. A group label denotes a disjoint set of
formal destinations (label, index). Graph interfaces and callbacks do
not determine the metric. No incidence or Gram matrix is constructed.
"""
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction

from category_equations import Category
from .embedding import _order
from .factored_metric import ProjectedMetric, _exact


def _dot(x, y):
    return sum((x[k]*y[k] for k in x.keys() & y.keys()), Fraction(0))


class LazyMetric:
    """Exact bilinear metric on sparse, named coefficient vectors.

    Missing coefficients are zero; unknown labels and inexact values are
    errors. The rows are an integral basis, not necessarily orthogonal.
    """

    def __init__(self, rows, pairing):
        self.rows = tuple(rows)
        self._rowset = frozenset(self.rows)
        if len(self._rowset) != len(self.rows):
            raise ValueError("basis labels must be distinct")
        self._pair = lambda x, y: _exact(pairing(x, y))

    @property
    def rank(self):
        return len(self.rows)

    def _vector(self, x):
        if not isinstance(x, Mapping):
            raise TypeError("expected a mapping from basis labels to coefficients")
        if not x.keys() <= self._rowset:
            raise ValueError("unknown basis label")
        return {k: _exact(v) for k, v in x.items()}

    def pairing(self, x, y):
        """Evaluate the bilinear form on exact rational coefficients."""
        return self._pair(self._vector(x), self._vector(y))

    def norm_squared(self, x):
        """Squared Euclidean norm; integer coefficients describe lattice points."""
        x = self._vector(x)
        return self._pair(x, x)

    def entry(self, i, j):
        """One Gram entry, computed only when requested."""
        return self.pairing({i: 1}, {j: 1})

    def as_oracle(self):
        """Use the existing cached coordinate metric/quotient infrastructure."""
        return ProjectedMetric(self.entry)

    def restrict(self, rows):
        """Coordinate sublattice, with the inherited metric."""
        rows = tuple(rows)
        if not set(rows) <= self._rowset:
            raise ValueError("unknown basis label")
        return LazyMetric(rows, self._pair)

    def _line_data(self, v):
        return self._pair(v, v), lambda x: self._pair(x, v)

    def quotient(self, line, *, pivot=None):
        """Project away a primitive line with a coefficient +1 or -1.

        The remaining original basis labels give a basis of the integral
        quotient. Other primitive lines require a general unimodular
        completion and are deliberately not supported by this shortcut.
        The returned metric can itself be restricted or quotiented.
        """
        v = self._vector(line)
        if any(c.denominator != 1 for c in v.values()):
            raise ValueError("quotient line must be integral")
        if pivot is None:
            pivot = next((k for k in self.rows if abs(v.get(k, 0)) == 1), None)
        if pivot not in v or abs(v[pivot]) != 1:
            raise ValueError("quotient requires a unit pivot coefficient")
        norm, pair_line = self._line_data(v)
        return LazyQuotient(self, v, pivot, norm, pair_line)


class LazyQuotient(LazyMetric):
    """Projected metric in a named integral complement of a primitive line."""

    def __init__(self, parent, v, pivot, norm, pair_line):
        self.line_squared = norm
        self.pivot = pivot
        self._parent = parent
        self._line = v

        def projected(x, y):
            return parent._pair(x, y) - pair_line(x)*pair_line(y)/norm

        super().__init__((k for k in parent.rows if k != pivot), projected)

    def coordinates(self, x):
        """Map parent coefficients to quotient coordinates by eliminating pivot."""
        x = self._parent._vector(x)
        scale = x.get(self.pivot, 0)/self._line[self.pivot]
        return {k: x.get(k, 0)-scale*self._line.get(k, 0) for k in self.rows}


@dataclass(frozen=True)
class IncidenceGroup:
    """One symbolic destination block and its uniform per-destination weight."""
    label: object
    support: frozenset
    cardinality: int
    unit_weight: Fraction

    @property
    def weight(self):
        return self.cardinality*_exact(self.unit_weight)


class LazyIncidenceLattice(LazyMetric):
    """Positive regularized weighted binary incidence metric."""

    def __init__(self, rows, groups, regularizer):
        self.groups = tuple(groups)
        self.regularizer = _exact(regularizer)
        if self.regularizer <= 0:
            raise ValueError("regularizer must be positive")
        rows = tuple(rows)
        rowset = frozenset(rows)
        if any(not g.support or not g.support <= rowset
               or type(g.cardinality) is not int or g.cardinality <= 0
               or _exact(g.unit_weight) <= 0 for g in self.groups):
            raise ValueError("invalid incidence group")
        if len({g.label for g in self.groups}) != len(self.groups):
            raise ValueError("group labels must be unique")
        groups, r = self.groups, self.regularizer

        def pairing(x, y):
            return r*_dot(x, y) + sum(
                (g.weight*sum(x.get(k, 0) for k in g.support)
                 *sum(y.get(k, 0) for k in g.support) for g in groups),
                Fraction(0))

        super().__init__(rows, pairing)

    @property
    def logical_destinations(self):
        """Number of incident destinations in the expanded interpretation."""
        return sum(g.cardinality for g in self.groups)

    def cancels(self, x):
        """True exactly when all incidence linear forms vanish."""
        x = self._vector(x)
        return all(sum(x.get(k, 0) for k in g.support) == 0 for g in self.groups)

    def _line_data(self, v):
        if self.cancels(v):
            # All incidence features descend unchanged; only rI projects.
            r = self.regularizer
            return r*_dot(v, v), lambda x: r*_dot(x, v)
        return super()._line_data(v)

    def restrict(self, rows):
        """Intersect the incident supports, dropping empty feature groups."""
        rows = tuple(rows)
        selected = frozenset(rows)
        if not selected <= self._rowset:
            raise ValueError("unknown basis label")
        groups = (IncidenceGroup(g.label, g.support & selected,
                                 g.cardinality, g.unit_weight)
                  for g in self.groups if g.support & selected)
        return LazyIncidenceLattice(rows, groups, self.regularizer)

    def bipartite_relation(self):
        """Discover the signed kernel generator for connected pair incidence.

        Reject non-pair, disconnected, or non-bipartite support graphs.
        This is not a general kernel or shortest-vector algorithm.
        """
        if self.rank < 2:
            raise ValueError("expected a connected pair graph")
        neighbors = {k: set() for k in self.rows}
        for g in self.groups:
            if len(g.support) != 2:
                raise ValueError("expected pair incidence groups")
            a, b = g.support
            neighbors[a].add(b)
            neighbors[b].add(a)
        signs = {self.rows[0]: 1}
        todo = [self.rows[0]]
        while todo:
            a = todo.pop()
            for b in neighbors[a]:
                if b not in signs:
                    signs[b] = -signs[a]
                    todo.append(b)
                elif signs[b] == signs[a]:
                    raise ValueError("pair graph is not bipartite")
        if len(signs) != self.rank:
            raise ValueError("pair graph is disconnected")
        return {k: signs[k] for k in self.rows}


def _edges(term):
    if not isinstance(term, Category) or term.is_identity() or term.is_zero():
        raise ValueError("expected an ordinary category term")
    edges = {(e.source, e.sink) for e in term.operations}
    if any(isinstance(k, Category) for edge in edges for k in edge):
        raise ValueError("category-valued endpoints are unsupported")
    return edges


def lazy_lattice(term, *, cardinalities=None, weights=None, regularizer=1,
                 rows=None):
    """Interpret a category equation as a lazy weighted incidence lattice.

    Each distinct sink label of a stored edge denotes a disjoint symbolic
    destination group; cardinalities default to 1, per-destination weights
    to 1. Reusing the same label uses the union of its incident sources,
    not a sum of multiplicities. Partially overlapping distinct labels
    must first be partitioned by the caller. The ordinary term is not
    changed and no graph equality with the expanded graph is asserted.

    Rows default to the edge sources; explicitly supplied rows may also
    include isolated generators. Source and destination namespaces must
    be disjoint. The connector is never called.
    """
    incoming = {}
    for a, d in _edges(term):
        incoming.setdefault(d, set()).add(a)
    sources = {a for support in incoming.values() for a in support}
    rows = _order(sources) if rows is None else tuple(rows)
    if not sources <= set(rows) or set(rows) & incoming.keys():
        raise ValueError("rows must include sources and be disjoint from destinations")
    cardinalities = {} if cardinalities is None else dict(cardinalities)
    weights = {} if weights is None else dict(weights)
    if not (cardinalities.keys() | weights.keys()) <= incoming.keys():
        raise ValueError("metadata for unknown destination group")
    groups = []
    for d in _order(incoming):
        count = cardinalities.get(d, 1)
        if type(count) is not int or count <= 0:
            raise ValueError("cardinality must be a positive integer")
        groups.append(IncidenceGroup(d, frozenset(incoming[d]),
                                     count, _exact(weights.get(d, 1))))
    return LazyIncidenceLattice(rows, groups, regularizer)


def lazy_pair_lattice(term, *, cardinality=1, weight=1, regularizer=1):
    """Alternate reading: each stored directed edge is a pair feature.

    Both endpoints are generators. Each edge represents a distinct
    destination block of the given cardinality and uniform weight.
    This is a different interpretation, not a graph rewrite of lazy_lattice.
    Edge expansion is not deferred; only destination multiplicity is.
    """
    edges = _edges(term)
    if any(a == b for a, b in edges):
        raise ValueError("pair features require two distinct endpoints")
    rows = _order({k for edge in edges for k in edge})
    groups = (IncidenceGroup(edge, frozenset(edge), cardinality, _exact(weight))
              for edge in _order(edges))
    return LazyIncidenceLattice(rows, groups, regularizer)
