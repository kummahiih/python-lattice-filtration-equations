"""Exact group-level cuts, signed witnesses and full incidence quotients."""
from dataclasses import dataclass, replace
from fractions import Fraction as F
from ._rational import native_fraction
from math import gcd, lcm
from types import MappingProxyType

from .symbolic_group_lattice import GroupVector


@dataclass(frozen=True)
class Cut:
    value: F
    side: frozenset
    additions: int
    comparisons: int
    capacity_bits: int
    scale_bits: int
    vertices: int
    edges: int


def minimum_cut(matrix):
    """Deterministic Stoer-Wagner on an undirected rational group graph.

    A nonempty proper side is returned. Zero capacities are permitted.
    Denominators are cleared once; contraction uses exact integers.
    Counts cover phase additions/comparisons and contraction additions,
    not allocation, input conversion, LCM or bit-level operations.
    """
    n = len(matrix)
    if n < 2 or any(len(row) != n for row in matrix):
        raise ValueError("expected square graph with at least two vertices")
    if any(type(x) not in (int, F) for row in matrix for x in row):
        raise TypeError("expected exact rational capacities")
    a = [list(map(native_fraction, row)) for row in matrix]
    if any(a[i][i] != 0 for i in range(n)) or any(
        a[i][j] < 0 or a[i][j] != a[j][i]
        for i in range(n) for j in range(i)):
        raise ValueError("expected symmetric nonnegative capacities and zero diagonal")
    edges = sum(a[i][j] > 0 for i in range(n) for j in range(i))
    scale = lcm(*(x.denominator for row in a for x in row))
    a = [[x.numerator*(scale//x.denominator) for x in row] for row in a]
    active = list(range(n))
    parts = [{i} for i in active]
    best = None
    side = frozenset()
    adds = comps = 0
    bits = max(x.bit_length() for row in a for x in row)
    while len(active) > 1:
        remaining = list(active)
        weights = [0]*n
        prev = None
        while remaining:
            v = remaining[0]
            for u in remaining[1:]:
                comps += 1
                if weights[u] > weights[v]:
                    v = u
            remaining.remove(v)
            if not remaining:
                comps += best is not None
                if best is None or weights[v] < best:
                    best, side = weights[v], frozenset(parts[v])
                for u in active:
                    if u != prev and u != v:
                        a[prev][u] += a[v][u]
                        a[u][prev] = a[prev][u]
                        adds += 1
                        bits = max(bits, a[prev][u].bit_length())
                parts[prev].update(parts[v])
                parts[v].clear()
                active.remove(v)
                break
            for u in remaining:
                weights[u] += a[v][u]
                adds += 1
                bits = max(bits, weights[u].bit_length())
            prev = v
    return Cut(F(best, scale), side, adds, comps, bits, scale.bit_length(), n, edges)


@dataclass(frozen=True)
class Component:
    groups: tuple
    signs: object  # None for an odd cycle; empty mapping for isolated group
    edges: tuple

    @property
    def size(self):
        return sum(g.size for g in self.groups)

    @property
    def kernel_rank(self):
        if not self.edges:
            return self.size
        return int(self.signs is not None)

    def complete_parameters(self):
        if not self.edges or self.signs is None:
            return None
        left = [g for g in self.groups if self.signs[g] == 1]
        right = [g for g in self.groups if self.signs[g] == -1]
        weights = {w for _, _, w in self.edges}
        if len(self.edges) != len(left)*len(right) or len(weights) != 1:
            return None
        return sum(g.size for g in left), sum(g.size for g in right), next(iter(weights))


def components(parent):
    neighbors = {g: {} for g in parent.groups}
    for (a, b), w in parent.pairs.items():
        neighbors[a][b] = neighbors[b][a] = w
    seen = set()
    result = []
    for root in parent.groups:
        if root in seen:
            continue
        signs = {root: 1}
        todo = [root]
        balanced = True
        while todo:
            a = todo.pop()
            for b in sorted(neighbors[a]):
                if b not in signs:
                    signs[b] = -signs[a]
                    todo.append(b)
                elif signs[b] == signs[a]:
                    balanced = False
        groups = tuple(sorted(signs))
        seen.update(groups)
        edges = tuple((a, b, neighbors[a][b]) for a in groups
                      for b in sorted(neighbors[a]) if a < b)
        result.append(Component(groups, MappingProxyType(signs if edges else {})
                                if balanced else None, edges))
    return tuple(result)


@dataclass(frozen=True)
class ShortestWitness:
    squared: F
    vector: GroupVector
    method: str
    cut: Cut = None
    cuts: tuple = ()
    search_nodes: int = 0
    search_pruned: int = 0
    search_edge_terms: int = 0

    def verify(self, parent, *, projected=False, max_groups=16):
        """Check integral attainment and replay the bounded exact search."""
        from .symbolic_group_lattice import SymbolicGroupLattice
        try:
            if (type(parent) is not SymbolicGroupLattice or type(projected) is not bool
                    or type(self.squared) not in (int,F) or self.squared<=0
                    or type(self.vector) is not GroupVector
                    or type(self.method) is not str or type(self.cuts) is not tuple
                    or any(type(x) is not int or x<0 for x in
                           (self.search_nodes,self.search_pruned,self.search_edge_terms))):
                return False
            metric = parent.kernel_quotient() if projected else parent
            return (metric.is_primitive(self.vector)
                    and metric.norm_squared(self.vector)==self.squared
                    and self==shortest_witness(parent,projected=projected,max_groups=max_groups))
        except (ValueError,TypeError,AttributeError,ArithmeticError,KeyError):
            return False


def _constant(values):
    return GroupVector(MappingProxyType(dict(values)))


def _singleton(g):
    return GroupVector(corrections=MappingProxyType({g.at(0): 1}))


def _cut(comp, r, projected):
    groups = comp.groups
    n = comp.size
    k = len(groups)
    index = {g: i for i, g in enumerate(groups)}
    a = [[0]*(k + int(not projected)) for _ in range(k + int(not projected))]
    if projected:
        for i, g in enumerate(groups):
            for j in range(i):
                a[i][j] = a[j][i] = r*g.size*groups[j].size/n
    else:
        for i, g in enumerate(groups):
            a[i][k] = a[k][i] = r*g.size
    for g, h, w in comp.edges:
        i, j = index[g], index[h]
        a[i][j] += w*g.size*h.size
        a[j][i] = a[i][j]
    cut = minimum_cut(a)
    selected = cut.side
    if not projected and k in selected:
        selected = frozenset(range(k+1))-selected
    elif projected and len(selected) > k-len(selected):
        # Complement changes only the sign of the class. Store fewer constants.
        selected = frozenset(range(k))-selected
    return cut, tuple(groups[i] for i in sorted(selected))


def _component_shortest(parent, comp, projected, max_groups):
    r, n = parent.regularizer, comp.size
    if not comp.edges:
        return None if projected else ShortestWitness(r, _singleton(comp.groups[0]), "isolated")
    g = min(comp.groups, key=lambda g: parent.diagonal[g])
    penalty = r/n if projected and comp.signs is not None else 0
    best = ShortestWitness(parent.diagonal[g]-penalty, _singleton(g), "singleton")
    if comp.signs is not None:
        # Keep the existing uniform complete bipartite closed form.
        if comp.complete_parameters() is not None:
            if not projected and r*n < best.squared:
                return ShortestWitness(r*n, _constant(comp.signs), "complete kernel")
            return best
        cut, selected = _cut(comp, r, projected)
        if cut.value < best.squared:
            return ShortestWitness(cut.value, _constant((g, comp.signs[g])
                                                        for g in selected), "minimum cut", cut)
        return ShortestWitness(best.squared, best.vector, best.method, cut)
    # Dropping frustration costs is a valid whole-group lower bound.
    cut, _ = _cut(comp, r, False)
    if cut.value >= best.squared:
        return ShortestWitness(best.squared, best.vector, "support cut bound", cut)
    if len(comp.groups) > max_groups:
        raise ValueError("signed group enumeration exceeds max_groups")
    # Exact signed search. The global sign symmetry removes half the leaves.
    # Partial energy consists only of nonnegative settled terms.
    groups = comp.groups
    index = {g: i for i, g in enumerate(groups)}
    earlier = [[] for _ in groups]
    for a, b, w in comp.edges:
        i, j = index[a], index[b]
        earlier[j].append((i, w*a.size*b.size))
    values = []
    nodes = pruned = edge_terms = 0
    def visit(cost, nonzero):
        nonlocal best, nodes, pruned, edge_terms
        nodes += 1
        if cost >= best.squared:
            pruned += 1
            return
        i = len(values)
        if i == len(groups):
            if nonzero:
                best = ShortestWitness(cost, _constant((g, v) for g, v in zip(groups, values)
                                                        if v), "signed branch and bound", cut)
            return
        for v in ((0, 1, -1) if nonzero else (0, 1)):
            edge_terms += len(earlier[i])
            extra = r*groups[i].size*v*v + sum(
                w*(values[j]+v)**2 for j, w in earlier[i])
            values.append(v)
            visit(cost+extra, nonzero or v != 0)
            values.pop()
    visit(F(0), False)
    return replace(best, cut=cut, search_nodes=nodes, search_pruned=pruned,
                   search_edge_terms=edge_terms)


def shortest_witness(parent, *, projected=False, max_groups=16):
    """Exact minimum, componentwise; projected means the entire kernel."""
    from .symbolic_group_lattice import SymbolicGroupLattice
    if type(parent) is not SymbolicGroupLattice or type(projected) is not bool:
        raise ValueError("expected a symbolic group lattice and Boolean projection option")
    if type(max_groups) is not int or max_groups < 1:
        raise ValueError("max_groups must be a positive integer")
    if not projected:
        # Every nonzero integral vector costs at least r. An isolated
        # coordinate attains it, regardless of other component complexity.
        for g in parent.groups:
            if parent.diagonal[g] == parent.regularizer:
                return ShortestWitness(parent.regularizer, _singleton(g), "isolated")
    best = None
    cuts = []
    nodes = pruned = terms = 0
    for comp in components(parent):
        candidate = _component_shortest(parent, comp, projected, max_groups)
        if candidate is None:
            continue
        if candidate.cut is not None:
            cuts.append(candidate.cut)
        nodes += candidate.search_nodes
        pruned += candidate.search_pruned
        terms += candidate.search_edge_terms
        if best is None or candidate.squared < best.squared:
            best = candidate
    if best is None:
        raise ValueError("zero-dimensional quotient has no nonzero vector")
    return replace(best, cuts=tuple(cuts), search_nodes=nodes,
                   search_pruned=pruned, search_edge_terms=terms)


def primitive(parent, x):
    """Integral-coordinate primitivity using constants and sparse corrections."""
    c, s = parent._vector(x)
    counts = dict.fromkeys(parent.groups, 0)
    divisor = 0
    for (g, _), v in s.items():
        value = c.get(g, 0)+v
        if F(value).denominator != 1:
            raise ValueError("expected integral vector")
        divisor = gcd(divisor, int(value))
        counts[g] += 1
    for g in parent.groups:
        if counts[g] < g.size:
            value = c.get(g, 0)
            if F(value).denominator != 1:
                raise ValueError("expected integral vector")
            divisor = gcd(divisor, int(value))
    return divisor == 1


@dataclass(frozen=True)
class CoordinateKernelBlock:
    """Identity basis of an isolated group, represented by one descriptor."""
    group: object

    @property
    def rank(self):
        return self.group.size

    def at(self, index):
        return GroupVector(corrections={self.group.at(index): 1})


def component_determinant(parent, comp):
    """Factor the Gram on one integral coordinate component."""
    from .symbolic_group_lattice import FactoredDeterminant, _det
    r = parent.regularizer
    groups = comp.groups
    if not comp.edges:
        return FactoredDeterminant(((r, comp.size),))
    complete = comp.complete_parameters()
    if complete is not None:
        p, q, m = complete
        return FactoredDeterminant(((r, 1), (r+q*m, p-1),
                                    (r+p*m, q-1), (r+(p+q)*m, 1)))
    from math import prod
    h = tuple(tuple(a.size*parent.diagonal[a] if a == b else
                    a.size*b.size*parent.pairs.get(tuple(sorted((a, b))), F(0))
                    for b in groups) for a in groups)
    return FactoredDeterminant(tuple((parent.diagonal[g], g.size-1) for g in groups)
                               + ((_det(h)/prod(g.size for g in groups), 1),))


class FullKernelQuotient:
    """Projection by all incidence relations; no expanded basis is stored.

    Isolated groups represent a whole coordinate kernel block. Other
    bipartite components store one signed constant line. Odd components
    have no kernel. The pivot chart is integral on integral inputs.
    """
    def __init__(self, parent):
        from .symbolic_group_lattice import SymbolicGroupLattice
        if type(parent) is not SymbolicGroupLattice:
            raise TypeError("expected a symbolic group lattice")
        self.parent = parent
        self.components = components(parent)
        self.kernel_rank = sum(c.kernel_rank for c in self.components)
        self.rank = parent.rank-self.kernel_rank
        self.kernel_basis = tuple(CoordinateKernelBlock(c.groups[0]) if not c.edges else
                                  _constant(c.signs) for c in self.components if c.kernel_rank)
        self.kernel_gram_factors = tuple(
            (parent.regularizer, c.size) if not c.edges else
            (parent.regularizer*c.size, 1)
            for c in self.components if c.kernel_rank)

    def coordinates(self, x):
        c, s = self.parent._vector(x)
        for comp in self.components:
            if not comp.edges:
                c.pop(comp.groups[0], None)
            elif comp.signs is not None:
                g = comp.groups[0]
                value = (c.get(g, 0)+s.get(g.at(0), 0))*comp.signs[g]
                for h in comp.groups:
                    c[h] = c.get(h, 0)-value*comp.signs[h]
        isolated = {comp.groups[0] for comp in self.components if not comp.edges}
        return GroupVector(c, {key: v for key, v in s.items() if key[0] not in isolated})

    def pairing(self, x, y):
        dots, sx, sy = self.parent._pair_data(x, y)
        r = self.parent.regularizer
        value = self.parent._pairing_data(dots, sx, sy)
        for comp in self.components:
            if not comp.edges:
                value -= r*dots[comp.groups[0]]
            elif comp.signs is not None:
                a = sum(comp.signs[g]*sx[g] for g in comp.groups)
                b = sum(comp.signs[g]*sy[g] for g in comp.groups)
                value -= r*a*b/comp.size
        return value

    def norm_squared(self, x):
        return self.pairing(x, x)

    def entry(self, i, j):
        return self.pairing({i: 1}, {j: 1})

    def is_primitive(self, x):
        # Check integrality even for coordinates eliminated by projection.
        primitive(self.parent, x)
        return primitive(self.parent, self.coordinates(x))

    def same_class(self, x, y):
        return self.norm_squared(x)+self.norm_squared(y)-2*self.pairing(x, y) == 0

    def determinant(self):
        from .symbolic_group_lattice import FactoredDeterminant
        factors = []
        for comp in self.components:
            if not comp.edges:
                continue  # Entire isolated component disappears, even in the factor list.
            det = component_determinant(self.parent, comp)
            if comp.signs is not None:
                det = det.divided_by(self.parent.regularizer*comp.size)
            factors.extend(det.factors)
        return FactoredDeterminant(tuple(factors))

    def shortest_witness(self, *, max_groups=16):
        return shortest_witness(self.parent, projected=True, max_groups=max_groups)

    def shortest_squared(self, *, max_groups=16):
        return self.shortest_witness(max_groups=max_groups).squared
