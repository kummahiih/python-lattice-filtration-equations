"""Group-cardinality interpretation of the original category pair algebra.

Only group labels and group-to-group directed edges are materialized.
A generator is (GeneratorGroup, index); distinct group names declare
disjoint namespaces. No connector callback is evaluated.
"""
from collections.abc import Mapping
from dataclasses import dataclass, field
from fractions import Fraction
from ._rational import native_fraction
from itertools import product
from math import prod
from types import MappingProxyType

from .factored_metric import _exact
from .lazy_lattice import _edges


@dataclass(frozen=True, order=True)
class GeneratorGroup:
    """A disjoint formal namespace, not an ordinary category label."""
    name: str
    size: int

    def __post_init__(self):
        if not isinstance(self.name, str) or not self.name:
            raise ValueError("group name must be a nonempty string")
        if type(self.size) is not int or self.size <= 0:
            raise ValueError("group size must be a positive integer")

    def __str__(self):
        return self.name

    def at(self, index):
        if type(index) is not int or not 0 <= index < self.size:
            raise ValueError("generator index out of range")
        return self, index


@dataclass(frozen=True)
class GroupVector:
    """A group-constant vector plus sparse coordinate corrections.

    Missing entries are zero; integer data describe lattice points.
    A sparse mapping alone is also accepted by the metric.
    """
    constants: Mapping = field(default_factory=dict)
    corrections: Mapping = field(default_factory=dict)

    def __post_init__(self):
        # A frozen record must not retain a caller-owned mutable dictionary.
        if not isinstance(self.constants,Mapping) or not isinstance(self.corrections,Mapping):
            raise TypeError("expected sparse mappings")
        constants,corrections = dict(self.constants),dict(self.corrections)
        for v in (*constants.values(),*corrections.values()):
            _exact(v)
        object.__setattr__(self,"constants",MappingProxyType(constants))
        object.__setattr__(self,"corrections",MappingProxyType(corrections))


@dataclass(frozen=True)
class FactoredDeterminant:
    """Exact product of rational powers with integer exponents.

    Construction never exponentiates; evaluate() explicitly expands it.
    """
    factors: tuple

    def __post_init__(self):
        factors = []
        for base,exponent in self.factors:
            base = _exact(base)
            if base<=0 or type(exponent) is not int:
                raise ValueError("expected positive rational bases and integer exponents")
            factors.append((base,exponent))
        object.__setattr__(self,"factors",tuple(factors))

    def evaluate(self):
        return prod((base ** exponent for base, exponent in self.factors),
                    start=Fraction(1))

    def divided_by(self, value):
        return FactoredDeterminant(self.factors + ((_exact(value), -1),))


def _det(matrix):
    """Exact elimination on the small group-constant Gram only."""
    a = [list(map(native_fraction, row)) for row in matrix]
    result = Fraction(1)
    for i in range(len(a)):
        # The matrix here is positive definite, so pivots are positive.
        pivot = a[i][i]
        result *= pivot
        for j in range(i+1, len(a)):
            scale = a[j][i] / pivot
            for k in range(i+1, len(a)):
                a[j][k] -= scale*a[i][k]
            a[j][i] = 0
    return result


class SymbolicGroupLattice:
    """Regularized pair-feature Gram of a group-level category term.

    Addition/subtraction are the upstream graph set operations. A reverse
    directed connection gives another feature, not a duplicate. Explicit
    groups can retain isolated generators after graph subtraction.
    """

    def __init__(self, term, *, groups=(), weight=1, weights=None, regularizer=1):
        edges = _edges(term)
        groups = set(groups) | {g for edge in edges for g in edge}
        if not groups or any(type(g) is not GeneratorGroup for g in groups):
            raise ValueError("expected symbolic GeneratorGroup endpoints")
        if len({g.name for g in groups}) != len(groups):
            raise ValueError("conflicting sizes for the same group namespace")
        if any(a == b for a, b in edges):
            raise ValueError("self/overlapping group blocks are unsupported")
        self.groups = tuple(sorted(groups))
        self._group_set = frozenset(groups)
        self.regularizer = _exact(regularizer)
        weight = _exact(weight)
        if self.regularizer <= 0 or weight <= 0:
            raise ValueError("regularizer and weights must be positive")
        weights = {} if weights is None else dict(weights)
        if not weights.keys() <= edges:
            raise ValueError("weight for an absent directed connection")
        pairs = {}
        for a, b in edges:
            w = _exact(weights.get((a, b), weight))
            if w <= 0:
                raise ValueError("weights must be positive")
            key = tuple(sorted((a, b)))
            pairs[key] = pairs.get(key, Fraction(0)) + w
        self.pairs = MappingProxyType(pairs)
        self.directed_blocks = len(edges)
        self.logical_features = sum(a.size*b.size for a, b in edges)
        self.rank = sum(g.size for g in self.groups)
        diagonal = dict.fromkeys(self.groups, self.regularizer)
        for (a, b), w in pairs.items():
            diagonal[a] += w*b.size
            diagonal[b] += w*a.size
        self.diagonal = MappingProxyType(diagonal)

    def _key(self, key):
        if not isinstance(key, tuple) or len(key) != 2:
            raise ValueError("expected (group, index)")
        g, i = key
        if g not in self._group_set:
            raise ValueError("unknown group")
        return g.at(i)

    def _vector(self, x):
        if isinstance(x, Mapping):
            x = GroupVector(corrections=x)
        if not isinstance(x, GroupVector):
            raise TypeError("expected GroupVector or sparse mapping")
        if not x.constants.keys() <= self._group_set:
            raise ValueError("unknown constant group")
        c = {g: _exact(v) for g, v in x.constants.items()}
        s = {self._key(k): _exact(v) for k, v in x.corrections.items()}
        return c, s

    def _moments(self, x):
        c, s = self._vector(x)
        delta = dict.fromkeys(self.groups, Fraction(0))
        for (g, _), v in s.items():
            delta[g] += v
        totals = {g: g.size*c.get(g, 0)+delta[g] for g in self.groups}
        return c, s, delta, totals

    def _pair_data(self, x, y):
        c, s, ds, sx = self._moments(x)
        d, t, dt, sy = self._moments(y)
        dots = {g: g.size*c.get(g, 0)*d.get(g, 0)
                   + c.get(g, 0)*dt[g] + d.get(g, 0)*ds[g]
                for g in self.groups}
        for key in s.keys() & t.keys():
            dots[key[0]] += s[key]*t[key]
        return dots, sx, sy

    def pairing(self, x, y):
        return self._pairing_data(*self._pair_data(x, y))

    def _pairing_data(self, dots, sx, sy):
        return sum((self.diagonal[g]*dots[g] for g in self.groups), Fraction(0)) + sum(
            (w*(sx[a]*sy[b]+sx[b]*sy[a])
             for (a, b), w in self.pairs.items()), Fraction(0))

    def norm_squared(self, x):
        return self.pairing(x, x)

    def entry(self, i, j):
        return self.pairing({i: 1}, {j: 1})

    def cancels(self, x):
        dots, sx, sy = self._pair_data(x, x)
        return all(b.size*dots[a]+a.size*dots[b]+2*sx[a]*sy[b] == 0
                   for a, b in self.pairs)

    def bipartite_relation(self):
        """One primitive signed kernel line, only for connected bipartite graphs."""
        neighbors = {g: set() for g in self.groups}
        for a, b in self.pairs:
            neighbors[a].add(b)
            neighbors[b].add(a)
        if len(neighbors) < 2:
            raise ValueError("expected a connected pair graph")
        signs = {self.groups[0]: 1}
        todo = [self.groups[0]]
        while todo:
            a = todo.pop()
            for b in neighbors[a]:
                if b not in signs:
                    signs[b] = -signs[a]
                    todo.append(b)
                elif signs[b] == signs[a]:
                    raise ValueError("pair graph is not bipartite")
        if len(signs) != len(neighbors):
            raise ValueError("pair graph is disconnected")
        return GroupVector(MappingProxyType(signs))

    def _complete_parameters(self, signs):
        left = [g for g in self.groups if signs[g] == 1]
        right = [g for g in self.groups if signs[g] == -1]
        if len(self.pairs) != len(left)*len(right) or len(set(self.pairs.values())) != 1:
            return None
        return sum(g.size for g in left), sum(g.size for g in right), next(iter(self.pairs.values()))

    def constant_gram(self):
        """Gram on integral group indicators, not a direct integral summand."""
        return tuple(tuple(
            a.size*self.diagonal[a] if a == b else
            a.size*b.size*self.pairs.get(tuple(sorted((a, b))), Fraction(0))
            for b in self.groups) for a in self.groups)

    @property
    def split_index(self):
        """Index of the sum of integral zero-sum and constant sublattices."""
        return prod(g.size for g in self.groups)

    def determinant(self):
        """Squared covolume, factoring independent coordinate components."""
        from .symbolic_cuts import component_determinant, components
        return FactoredDeterminant(tuple(factor for comp in components(self)
            for factor in component_determinant(self, comp).factors))

    def quotient(self):
        """Project the connected bipartite incidence kernel line lazily."""
        return SignedGroupQuotient(self, self.bipartite_relation())

    def kernel_quotient(self):
        """Project all incidence relations, including isolated coordinate blocks."""
        from .symbolic_cuts import FullKernelQuotient
        return FullKernelQuotient(self)

    def is_primitive(self, x):
        """Check integral coordinate gcd without expanding constant groups."""
        from .symbolic_cuts import primitive
        return primitive(self, x)

    def shortest_witness(self, *, projected=False, max_groups=16):
        """Exact symbolic witness; projected means the entire incidence kernel."""
        from .symbolic_cuts import shortest_witness
        return shortest_witness(self, projected=projected, max_groups=max_groups)

    def shortest_squared(self, *, projected=False, max_groups=16):
        return self.shortest_witness(projected=projected, max_groups=max_groups).squared

    def shortest_squared_reference(self, *, projected=False, max_groups=16):
        """Exact connected bipartite minimum; exponential in group count
        outside the uniform complete bipartite family. No vertex enumeration.
        """
        if type(projected) is not bool or type(max_groups) is not int or max_groups<1:
            raise ValueError("expected Boolean projected and positive group budget")
        signs = self.bipartite_relation().constants
        r, n = self.regularizer, self.rank
        complete = self._complete_parameters(signs)
        if complete is not None:
            p, q, m = complete
            if projected:
                return m*min(p, q)+r*Fraction(n-1, n)
            return min(n*r, r+m*min(p, q))
        if len(self.groups) > max_groups:
            raise ValueError("group cut enumeration exceeds max_groups")
        # A partial group in a minimizing cut can move to an endpoint
        # of its feasible interval (concavity); only singleton and
        # whole-group union cuts are needed.
        best = min(self.diagonal[g]-r + (r*Fraction(n-1, n) if projected else r)
                   for g in self.groups)
        for bits in product((False, True), repeat=len(self.groups)):
            selected = {g for g, bit in zip(self.groups, bits) if bit}
            k = sum(g.size for g in selected)
            if k == 0 or (projected and k == n):
                continue
            cut = sum((w*a.size*b.size for (a, b), w in self.pairs.items()
                       if (a in selected) != (b in selected)), Fraction(0))
            penalty = r*Fraction(k*(n-k), n) if projected else r*k
            best = min(best, cut+penalty)
        return best

    def restrict(self, selections):
        """Inherited coordinate sublattice, not deletion of features.

        Map groups to ranges or explicit index sets. Range validation
        does not enumerate its members. Only sparse queries are supported.
        """
        return RestrictedGroupMetric(self, selections)

    def storage_counts(self):
        """Counts of retained mathematical descriptors, not bytes or timing."""
        return {"groups": len(self.groups), "directed_blocks": self.directed_blocks,
                "weighted_blocks": len(self.pairs), "diagonal_scalars": len(self.diagonal),
                "materialized_generators": 0, "materialized_pair_features": 0,
                "materialized_full_gram_entries": 0}


class SignedGroupQuotient:
    """Quotient on representatives; eliminate one unit pivot for a basis."""

    def __init__(self, parent, line):
        if type(parent) is not SymbolicGroupLattice:
            raise TypeError("expected a symbolic group lattice")
        # The closed formula subtracts r/n times the signed pairing.
        # This is the Schur correction only for a primitive signed
        # incidence-kernel line spanning the entire kernel.
        expected = parent.bipartite_relation().constants
        c,s = parent._vector(line)
        if (any(s.values()) or set(c)!=set(expected)
                or not any(all(c[g]==sign*expected[g] for g in expected)
                           for sign in (-1,1))):
            raise ValueError("expected the connected primitive signed kernel line")
        self.parent, self.line = parent, GroupVector(c)
        self.rank = parent.rank-1
        self.line_squared = parent.rank*parent.regularizer
        self.pivot = parent.groups[0].at(0)

    def _signed_sum(self, totals):
        return sum((self.line.constants[g]*totals[g] for g in self.parent.groups),
                   Fraction(0))

    def pairing(self, x, y):
        dots, sx, sy = self.parent._pair_data(x, y)
        return self.parent._pairing_data(dots, sx, sy) - (
            self.parent.regularizer*self._signed_sum(sx)*self._signed_sum(sy)
            / self.parent.rank)

    def norm_squared(self, x):
        return self.pairing(x, x)

    def entry(self, i, j):
        return self.pairing({i: 1}, {j: 1})

    def coordinates(self, x):
        """Compressed representative with pivot coordinate zero."""
        c, s = self.parent._vector(x)
        g = self.pivot[0]
        scale = (c.get(g, 0)+s.get(self.pivot, 0))/self.line.constants[g]
        return GroupVector({h: c.get(h, 0)-scale*self.line.constants[h]
                            for h in self.parent.groups}, s)

    def determinant(self):
        return self.parent.determinant().divided_by(self.line_squared)

    def shortest_witness(self, *, max_groups=16):
        return self.parent.shortest_witness(projected=True, max_groups=max_groups)

    def shortest_squared(self, *, max_groups=16):
        return self.shortest_witness(max_groups=max_groups).squared

    def is_primitive(self, x):
        from .symbolic_cuts import primitive
        primitive(self.parent, x)
        return primitive(self.parent, self.coordinates(x))

    def same_class(self, x, y):
        return self.norm_squared(x)+self.norm_squared(y)-2*self.pairing(x, y) == 0


class RestrictedGroupMetric:
    """Sparse coordinate queries on a restriction with inherited diagonal."""

    def __init__(self, parent, selections):
        self.parent = parent
        selected = {}
        for g, indices in selections.items():
            if g not in parent._group_set:
                raise ValueError("unknown selected group")
            if isinstance(indices, range):
                if indices:
                    g.at(indices[0])
                    g.at(indices[-1])
            else:
                indices = frozenset(indices)
                for i in indices:
                    g.at(i)
            selected[g] = indices
        self.selections = MappingProxyType(selected)
        self.rank = sum(len(indices) for indices in selected.values())

    def _check(self, x):
        if not isinstance(x, Mapping):
            raise TypeError("restriction accepts sparse mappings only")
        for key in x:
            g, i = self.parent._key(key)
            if i not in self.selections.get(g, ()):
                raise ValueError("generator not selected")
        return x

    def pairing(self, x, y):
        return self.parent.pairing(self._check(x), self._check(y))

    def norm_squared(self, x):
        return self.pairing(x, x)

    def entry(self, i, j):
        return self.pairing({i: 1}, {j: 1})


def symbolic_group_lattice(term, **kwargs):
    """Interpret ordinary upstream category operations on symbolic labels."""
    return SymbolicGroupLattice(term, **kwargs)
