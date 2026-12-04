"""LXXXI: exact metrics on disjoint symbolic generator blocks.

The upstream Category operates on block labels, never on their members.
Directed block edges are distinct features; repeated edges are set union.
"""
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction as F
from .factored_metric import _exact
from .lazy_lattice import _edges


@dataclass(frozen=True, order=True)
class GeneratorGroup:
    """Disjoint namespace of formal coordinates (group, index)."""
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
            raise ValueError("index outside group")
        return (self, index)


@dataclass(frozen=True)
class FactoredDeterminant:
    """Squared covolume; expansion is explicit, never implicit."""
    factors: tuple

    def expand(self):
        value = F(1)
        for base, exponent in self.factors:
            value *= base ** exponent
        return value


def _det(matrix):
    """Exact elimination, only on the group-constant matrix."""
    a = [list(row) for row in matrix]
    value = F(1)
    for i in range(len(a)):
        pivot = a[i][i]
        value *= pivot
        # The matrix is similar to a positive definite symmetric matrix.
        for j in range(i+1, len(a)):
            ratio = a[j][i] / pivot
            for k in range(i+1, len(a)):
                a[j][k] -= ratio * a[i][k]
    return value


@dataclass(frozen=True)
class SignedLine:
    """One sign per group, not per coordinate."""
    signs: tuple

    def coefficient(self, coordinate):
        group, index = coordinate
        group.at(index)
        return dict(self.signs)[group]

    @property
    def support_size(self):
        return sum(g.size for g, _ in self.signs)


class SymbolicLattice:
    """A regularized pair-feature metric with a sparse coefficient API."""

    def __init__(self, term, *, groups=(), weight=1, weights=None, regularizer=1):
        edges = _edges(term)
        groups = set(groups) | {g for edge in edges for g in edge}
        if any(not isinstance(g, GeneratorGroup) for g in groups):
            raise ValueError("use GeneratorGroup labels, not ordinary labels")
        if len({g.name for g in groups}) != len(groups):
            raise ValueError("conflicting sizes for the same group namespace")
        if any(a == b for a, b in edges):
            raise ValueError("overlapping product sides require disjoint partition")
        self.groups = tuple(sorted(groups))
        if not self.groups:
            raise ValueError("at least one group required")
        self._group_set = frozenset(groups)
        self.regularizer = _exact(regularizer)
        weight = _exact(weight)
        weights = {} if weights is None else dict(weights)
        if self.regularizer <= 0 or weight <= 0 or not weights.keys() <= edges:
            raise ValueError("positive regularizer and valid edge weights required")
        self.edges = tuple((a, b, _exact(weights.get((a,b), weight)))
                           for a,b in sorted(edges))
        if any(w <= 0 for _,_,w in self.edges):
            raise ValueError("positive edge weights required")
        self.diagonal = dict.fromkeys(self.groups, self.regularizer)
        self._neighbors = {g: {} for g in self.groups}
        for a,b,w in self.edges:
            self.diagonal[a] += b.size*w
            self.diagonal[b] += a.size*w
            for g,h in ((a,b),(b,a)):
                self._neighbors[g][h] = self._neighbors[g].get(h,F(0))+w

    @property
    def rank(self):
        return sum(g.size for g in self.groups)

    @property
    def logical_features(self):
        return sum(a.size*b.size for a,b,_ in self.edges)

    @property
    def storage_counts(self):
        """Counts of records, not bytes, and never logical coordinates."""
        return {"groups": len(self.groups), "directed_blocks": len(self.edges),
                "diagonal_entries": len(self.diagonal),
                "neighbor_entries": sum(map(len,self._neighbors.values())),
                "materialized_generators": 0, "materialized_pair_features": 0}

    def _vector(self, x):
        if not isinstance(x, Mapping):
            raise TypeError("expected sparse mapping")
        result = {}
        for (g,i),v in x.items():
            if g not in self._group_set:
                raise ValueError("unknown group")
            g.at(i)
            v = _exact(v)
            if v:
                result[g,i] = v
        return result

    @staticmethod
    def _sums(x):
        sums = {}
        for (g,_),v in x.items():
            sums[g] = sums.get(g,F(0))+v
        return sums

    def _line_values(self, line):
        values = dict(line.signs)
        if (len(values) != len(line.signs) or values.keys() != self._group_set
                or any(type(s) is not int or abs(s) != 1 for s in values.values())):
            raise ValueError("invalid symbolic signed line")
        return values

    def _sums_for(self, x):
        if isinstance(x, SignedLine):
            return {g:g.size*s for g,s in self._line_values(x).items()}
        return self._sums(self._vector(x))

    def pairing(self, x, y):
        if isinstance(y, SignedLine) and not isinstance(x, SignedLine):
            x,y = y,x
        if isinstance(x, SignedLine):
            signs = self._line_values(x)
            sx = {g:g.size*s for g,s in signs.items()}
            sy = self._sums_for(y)
            result = sum((self.diagonal[g]*s*sy.get(g,0)
                          for g,s in signs.items()), F(0))
            for a,b,w in self.edges:
                result += w*(sx[a]*sy.get(b,0)+sx[b]*sy.get(a,0))
            return result
        x,y = self._vector(x),self._vector(y)
        sx,sy = self._sums(x),self._sums(y)
        result = sum((self.diagonal[g]*v*y.get((g,i),0)
                      for (g,i),v in x.items()), F(0))
        for a,b,w in self.edges:
            result += w*(sx.get(a,0)*sy.get(b,0)+sx.get(b,0)*sy.get(a,0))
        return result

    def norm_squared(self, x):
        return self.pairing(x,x)

    def entry(self, i, j):
        return self.pairing({i:1},{j:1})

    def cancels(self, x):
        if isinstance(x, SignedLine):
            signs = self._line_values(x)
            return all(signs[a]+signs[b] == 0 for a,b,_ in self.edges)
        x = self._vector(x)
        norm = self.norm_squared(x)
        return norm == self.regularizer*sum(v*v for v in x.values())

    def restrict(self, selected):
        """Coordinate sublattice, not the induced graph; retain old diagonal.

        Only the explicitly selected coordinates are stored. No full row set
        is needed. The existing LazyMetric is appropriate for this small chart.
        """
        from .lazy_lattice import LazyMetric
        selected = tuple(selected)
        self._vector(dict.fromkeys(selected,1))
        return LazyMetric(selected,self.pairing)

    def constant_metric(self):
        """Gram on integral group indicators, not an integral complement."""
        return tuple(tuple(g.size*(self.diagonal[g] if g == h else
                                  h.size*self._neighbors[g].get(h,F(0)))
                           for h in self.groups) for g in self.groups)

    def determinant(self):
        # Operator on constant values, rather than the indicator Gram:
        # divide its rows by group sizes.
        matrix = tuple(tuple(v/g.size for v in row)
                       for g,row in zip(self.groups,self.constant_metric()))
        factors = tuple((self.diagonal[g],g.size-1) for g in self.groups
                        if g.size>1)
        return FactoredDeterminant(factors+((_det(matrix),1),))

    def signed_line(self):
        """Connected bipartite incidence kernel; reject other cases."""
        if not self.edges:
            raise ValueError("expected a connected pair graph")
        first = self.groups[0]
        signs = {first:1}
        todo = [first]
        while todo:
            a = todo.pop()
            for b in self._neighbors[a]:
                if b not in signs:
                    signs[b] = -signs[a]
                    todo.append(b)
                elif signs[a] == signs[b]:
                    raise ValueError("not bipartite")
        if len(signs) != len(self.groups):
            raise ValueError("not connected")
        return SignedLine(tuple((g,signs[g]) for g in self.groups))

    def complete_bipartite(self):
        """Recognize complete bipartite geometry, including merged blocks.

        Direction is irrelevant to the metric but opposite directed features
        contribute their combined weight. No claim of contextual equality.
        """
        line = self.signed_line()
        left = [g for g,s in line.signs if s == 1]
        right = [g for g,s in line.signs if s == -1]
        if not right:
            raise ValueError("expected two nonempty sides")
        w = next(iter(self._neighbors[left[0]].values()))
        if any(len(self._neighbors[g]) != len(right) or
               any(v != w for v in self._neighbors[g].values()) for g in left):
            raise ValueError("not uniform complete bipartite geometry")
        return sum(g.size for g in left),sum(g.size for g in right),w

    def shortest_squared(self):
        p,q,m = self.complete_bipartite()
        return min((p+q)*self.regularizer,self.regularizer+m*min(p,q))

    def cut_shortest_squared(self, *, projected=False, max_groups=16):
        """Exact connected bipartite blow-up minimum via group cuts.

        The exponential bound is in the number of blocks, not generators.
        Use shortest_squared() for the fast uniform complete bipartite case.
        """
        self.signed_line()
        k = len(self.groups)
        if type(max_groups) is not int or max_groups < k:
            raise ValueError("group-cut enumeration exceeds max_groups")
        r,n = self.regularizer,self.rank

        def penalty(t):
            return r*F(t*(n-t),n) if projected else r*t

        # A singleton of minimum weighted degree is always a candidate.
        best = min(self.diagonal.values())-r+penalty(1)
        # Union of entire groups. In the original lattice include the
        # full set (the signed line); in the quotient it is zero.
        for mask in range(1,(1<<k)-int(projected)):
            selected = {g for i,g in enumerate(self.groups) if mask & (1<<i)}
            t = sum(g.size for g in selected)
            cut = sum((w*a.size*b.size for a,b,w in self.edges
                       if (a in selected) != (b in selected)), F(0))
            best = min(best,cut+penalty(t))
        return best

    def bipartite_determinant(self):
        p,q,m = self.complete_bipartite()
        r = self.regularizer
        return FactoredDeterminant(((r,1),(r+q*m,p-1),(r+p*m,q-1),
                                   (r+(p+q)*m,1)))

    def quotient(self):
        return SymbolicQuotient(self,self.signed_line())


class SymbolicQuotient:
    """Projection of all parent representatives modulo the signed line.

    Pairing accepts sparse parent representatives, including the pivot.
    Dropping the pivot gives a primitive integral chart without listing it.
    """
    def __init__(self,parent,line):
        if not parent.cancels(line) or line != parent.signed_line():
            raise ValueError("expected the connected bipartite signed line")
        self.parent,self.line = parent,line
        self.pivot = line.signs[0][0].at(0)
        self._signs = dict(line.signs)
        self.line_squared = parent.regularizer*parent.rank

    @property
    def rank(self):
        return self.parent.rank-1

    def signed_sum(self,x):
        return sum((self._signs[g]*s for g,s in
                    self.parent._sums_for(x).items()),F(0))

    def pairing(self,x,y):
        return (self.parent.pairing(x,y) -
                self.parent.regularizer*self.signed_sum(x)*self.signed_sum(y)
                /self.parent.rank)

    def entry(self,i,j):
        return self.pairing({i:1},{j:1})

    def norm_squared(self,x):
        return self.pairing(x,x)

    def determinant(self):
        return FactoredDeterminant(self.parent.determinant().factors+
                                   ((self.line_squared,-1),))

    def cut_shortest_squared(self, *, max_groups=16):
        return self.parent.cut_shortest_squared(projected=True,
                                                max_groups=max_groups)

    def shortest_squared(self):
        p,q,m = self.parent.complete_bipartite()
        n = p+q
        return m*min(p,q)+self.parent.regularizer*F(n-1,n)
