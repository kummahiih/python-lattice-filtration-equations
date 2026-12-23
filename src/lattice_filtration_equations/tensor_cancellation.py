"""CCXII. Balanced comparisons as equations on relabeled tensor flags."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from .discard_roots import meet, seal
from .semantics import context_equal
from .tensor_filters import _diagonal, _marked
from .tensor_subgrids import Certificate, _ranks, _validate


# Each pair of digits denotes one cell. The first rule is the worked example.
_SIX = (
    (12, 21, 13, 32, 24, 15, 25, 43, 33, 14, 41, 23),
    (12, 31, 13, 22, 23, 14, 34, 15, 41, 33, 35, 43),
    (13, 21, 23, 15, 31, 24, 25, 32, 42, 33, 34, 43),
    (13, 21, 23, 15, 41, 22, 25, 44, 42, 33, 34, 43),
    (13, 22, 23, 14, 24, 31, 32, 25, 41, 33, 35, 43),
    (13, 31, 33, 15, 42, 23, 24, 43, 41, 32, 35, 44),
)
SIX = tuple(tuple((divmod(u, 10), divmod(v, 10)) for u, v in zip(rule[::2], rule[1::2]))
            for rule in _SIX)
CELLS = tuple(product(range(1, 5), range(1, 6)))


def _balanced(frame, pairs):
    pairs = tuple((u, v) for u, v in pairs)
    ends = [x for pair in pairs for x in pair]
    if (not pairs or any(not isinstance(x, tuple) or not x for x in ends)
            or any(len(x) != len(ends[0]) or x not in frame.universe for x in ends)
            or any(u == v for u, v in pairs)):
        raise ValueError("Expected pairs of distinct cells of a common dimension on this frame")
    for axis in range(len(ends[0])):
        if Counter(u[axis] for u, v in pairs) != Counter(v[axis] for u, v in pairs):
            raise ValueError("Unbalanced label counts")
    return pairs


def _closed(frame, graph):
    state = frame.state(graph)
    if state.sources or state.sinks or state.passes:
        raise ValueError("Expected a closed comparison graph")


def balanced_sides(frame, graph, pairs):
    """Two terms to compare with context_equal, on any finite tensor grid.

    The input is a closed order graph. Check balance with multiplicity,
    then read each distinct pair once. Shared endpoints are allowed.
    """
    pairs = tuple(dict.fromkeys(_balanced(frame, pairs)))
    _closed(frame, graph)
    x, y = pairs[0]
    marker = seal(frame, frame.C(x)*frame.C(y))
    rest = tuple(label for label in frame.labels if label not in (x, y))

    def side(oriented):
        result = marker
        for u, v in oriented:
            # Extend u ↦ x and v ↦ y by matching the remaining labels in order.
            images = dict(zip((z for z in frame.labels if z not in (u, v)), rest))
            images[u], images[v] = x, y
            edge = meet(graph, seal(frame, frame.C(u)*frame.C(v)))
            view = frame.relabel(edge, tuple(images[z] for z in frame.labels))
            result = meet(result, frame.term(view.target))
        return result

    return side(pairs), side(_reverse(pairs))


class CancellationEquation:
    """An empty result tests a balanced list in both directions on a total preorder.

    The inputs are the closed graph and fixed permutations of it. Relabeling
    is an explicit action on the frame, outside the ordinary term operations.
    """

    def __init__(self, frame, pairs):
        pairs = _balanced(frame, pairs)
        if len({x for pair in pairs for x in pair}) != 2*len(pairs):
            raise ValueError("Expected disjoint pairs of cells on this frame")
        self.frame = frame
        self.pairs = pairs
        c = frame.C
        mask = c()
        for u, v in pairs:
            mask = mask + c(u)*c(v) + c(v)*c(u)
        self.mask = seal(frame, mask)
        # Shift the pairs cyclically and interchange the two sides.
        self.images = []
        for k in range(1, len(pairs)):
            perm = {}
            for (u, v), (x, y) in zip(pairs, pairs[k:]+pairs[:k]):
                perm[u], perm[v] = y, x
            self.images.append(tuple(perm.get(x, x) for x in frame.labels))

    def __call__(self, graph):
        """Return the closed term of missing arrows forced by all the other pairs."""
        _closed(self.frame, graph)
        # Masking commutes with every permutation here and saves rebuilding
        # irrelevant edges. Do not feed one shifted view into the next.
        local = meet(self.mask, graph)
        result = self.mask
        for images in self.images:
            shifted = self.frame.relabel(local, images).target
            result = meet(result, self.frame.term(shifted))
        return result - graph


def _times(table):
    n, m, times = _validate(table, allow_five=True)
    if (n, m) != (4, 5):
        raise ValueError("Expected a 4 by 5 table")
    return times


def network(table, frame=None):
    """Mark the proposed stages without assuming they come from a tensor."""
    return _marked(_diagonal(_times(table)), CELLS, frame)


def _reverse(pairs):
    return tuple((v, u) for u, v in pairs)


@cache
def rules():
    """Disjoint balanced triples, quadruples and the six extra rules, up to reversal."""
    singles = [(u, v) for u, v in combinations(CELLS, 2) if u[0] < v[0] and u[1] > v[1]]
    singles += list(_reverse(singles))

    def imbalance(edges):
        return tuple(sum((u[axis] == i) - (v[axis] == i) for u, v in edges)
                     for axis, n in enumerate((4, 5)) for i in range(1, n+1))

    # Join halves whose row and column imbalances cancel.
    halves = defaultdict(list)
    for first, second in combinations(singles, 2):
        if set(first).isdisjoint(second):
            halves[imbalance((first, second))].append((first, second))
    small = set()

    def add(edges):
        if len({x for edge in edges for x in edge}) == 2*len(edges):
            small.add(min(tuple(sorted(edges)), tuple(sorted(_reverse(edges)))))

    for gap, rights in halves.items():
        lefts = halves.get(tuple(-d for d in gap), ())
        for left in lefts:
            for right in rights:
                add(left+right)
    for edge in singles:
        for right in halves.get(imbalance(_reverse((edge,))), ()):
            add((edge,)+right)
    return tuple(sorted(small, key=lambda p: (len(p), p))) + SIX


def obstruction(table):
    """Return a contradiction for a 4×5 order or None if the order is feasible.

    This uses the equivalent comparison test. Use CancellationEquation
    with the returned arrows to replay the failing equation on a graph.
    """
    t = dict(zip(CELLS, _times(table)))
    for pairs in rules():
        for oriented in (pairs, _reverse(pairs)):
            if (all(t[u] <= t[v] for u, v in oriented)
                    and any(t[u] < t[v] for u, v in oriented)):
                return Certificate(arrows=oriented)
    return None


def failures(net):
    """Evaluate the full system on a 4×5 comparison network, yielding nonzero terms."""
    if net.frame.universe != frozenset(CELLS):
        raise ValueError("Expected the marked 4 by 5 grid")
    for pairs in rules():
        error = CancellationEquation(net.frame, pairs)(net.term)
        if not context_equal(error, net.frame.C()):
            yield pairs, error


_ROWS, _COLS = (0, 1, 3, 5), (0, 1, 4, 7, 8)


def _check(word):
    if not isinstance(word, str) or len(word) != 6 or set(word) - set("+-0"):
        raise ValueError("Use six signs from +, - and 0")


def refinement(word):
    """Order the six equal pairs of the worked example independently."""
    _check(word)
    offset = dict.fromkeys(CELLS, 0)
    for (u, v), sign in zip(SIX[0], word):
        offset[v] = {"+": 1, "-": -1, "0": 0}[sign]
    t = _ranks([(_ROWS[i-1]+_COLS[j-1], offset[i, j]) for i, j in CELLS])
    return tuple(t[k:k+5] for k in range(0, 20, 5))


def realize(word):
    """Construct two integer Gram diagonals for a feasible refinement."""
    _check(word)
    p, q = word.count("+"), word.count("-")
    if bool(p) != bool(q):
        raise ValueError("One strict direction with no opposite strict step")
    a, b, c, d, e, _ = ({"+": q, "-": -p, "0": 0}[s] for s in word)
    row = (0, 0, 0, c+d+e)
    col = (0, -a, -a-b, -a-b+e, -a-b+e+c)
    # A row difference moves by at most pq and a column difference by 2pq.
    scale = 3*p*q+1
    return Certificate(weights=tuple(tuple(2**(scale*x+y) for x, y in zip(base, delta))
                                     for base, delta in ((_ROWS, row), (_COLS, col))))


def main():
    for word in ("++++++", "-+++++", "+00000", "000000"):
        table = refinement(word)
        net = network(table)
        equation = CancellationEquation(net.frame, SIX[0])
        error = equation(net.term)
        result = obstruction(table) or realize(word)
        print(word, "root", context_equal(error, net.frame.C()),
              "missing", len(error.operations), "verified", result.verify(table))


if __name__ == "__main__":
    main()
