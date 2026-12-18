"""Exact reductions of the finite divisibility walk.

Two objectives are deliberately separate. Positive terms need one product
per directed rectangle. For a smaller additive tree we optimize over the
symmetric form described in doc/divisibility-minimum.md. All covers are
set unions, so even overlapping rectangles create each directed arc once.
"""
from dataclasses import dataclass
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import add

from category_equations import TermIs, from_operator

from .compositional_deduction import expression_cost
from .divisibility_walk import DivisibilityWalk, _diagonal, network
from .filtration import canonical_filtration
from .semantics import context_equal


Side = tuple[int, ...]
Box = tuple[Side, Side]


@dataclass(frozen=True)
class Peel:
    """Unit block of the current nonisolated graph and its selected star."""

    unit: Side
    leaf: int
    center: int
    neighbors: Side


@dataclass(frozen=True)
class Minimum:
    term: object
    blocks: tuple[Box, ...]
    peels: tuple[Peel, ...] = ()
    repair: Side = ()

    @property
    def products(self):
        return count_products(self.term)

    @property
    def cost(self):
        return expression_cost(self.term)


def count_products(term):
    """Count product occurrences in the syntax tree, even on shared branches."""
    if TermIs.terminal(term):
        return 0
    p = term.processed_term
    return int(TermIs.arrow(term)) + count_products(p.sink) + count_products(p.source)


def _frame(walk, limit):
    if not isinstance(walk, DivisibilityWalk):
        raise TypeError("Expected a divisibility walk")
    n = len(walk.degrees)
    if not 2 <= n <= limit:
        raise ValueError(f"This exact search supports 2 through {limit} labels")
    return tuple(range(1, n+1))


def _peel(walk, labels):
    """Recompute the canonical filtration after each deletion, ignoring isolates."""
    arcs = walk.arcs
    peels = []
    while arcs:
        neighbors = {i: tuple(j for j in labels if (i, j) in arcs) for i in labels}
        active = tuple(i for i in labels if neighbors[i])
        if not peels:
            stages = walk.stages
        else:
            gram = _diagonal(tuple(len(neighbors[i])**walk.walkers for i in active))
            stages = canonical_filtration(gram)
        if stages[1].quotient_det_squared != 1:
            break
        unit = tuple(active[v.index(1)] for v in stages[1].basis)
        leaf = unit[0]
        center, = neighbors[leaf]
        peels.append(Peel(unit, leaf, center, neighbors[center]))
        arcs = frozenset((i, j) for i, j in arcs if center not in (i, j))
    return tuple(peels), arcs


def _maximal_boxes(arcs):
    """Nonempty intersections of rows and their sets of containing rows."""
    rows = {i: frozenset(j for a, j in arcs if a == i) for i in {a for a, _ in arcs}}
    common = {frozenset(j for _, j in arcs)}
    for row in rows.values():
        common |= {x & row for x in common}
    for right in common:
        if right:
            left = tuple(sorted(i for i, row in rows.items() if right <= row))
            if left:
                yield left, tuple(sorted(right))


def _subsets(items):
    for size in range(1, len(items)+1):
        yield from combinations(items, size)


def _hub_boxes(walk, labels):
    """All oriented rectangles off the hub. Either side can expose its ports."""
    rows = {i: frozenset(j for j in labels if (i, j) in walk.arcs) for i in labels}
    active = tuple(i for i in labels if rows[i])
    for left in _subsets(active):
        right = frozenset.intersection(*(rows[i] for i in left))
        for sub in _subsets(sorted(right)):
            yield left, sub


def _cover(edges, boxes, ports=None):
    """Exact finite set cover. With ports, charge each symmetric block and repair."""
    paired = ports is not None
    bits = {edge: 1 << k for k, edge in enumerate(sorted(edges))}
    options = {bit: [] for bit in bits.values()}
    for left, right in sorted(boxes, key=lambda box: (len(box[0]), box)):
        area = 0
        for i, j in product(left, right):
            edge = (min(i, j), max(i, j)) if paired else (i, j)
            area |= bits[edge]
        # One extra plus per block. The base case subtracts the unused
        # plus when the repair is empty. The outer hub costs six separately.
        cost = 2*len(left) + len(right) + 3 if paired else 1
        heads = sum(1 << i for i in left) if paired else 0
        for bit, choices in options.items():
            if area & bit:
                choices.append(((left, right), area, heads, cost))
    order = sorted(options, key=lambda bit: len(options[bit]))

    @lru_cache(None)
    def solve(todo, missing):
        if not todo:
            return (missing.bit_count()-int(not missing) if paired else 0), ()
        bit = next(k for k in order if k & todo)
        best = None
        for box, area, heads, cost in options[bit]:
            remaining, plan = solve(todo & ~area, missing & ~heads)
            candidate = cost + remaining, (box,)+plan
            if best is None or candidate[0] < best[0]:
                best = candidate
        if best is None:
            raise ArithmeticError("Uncovered edge")
        return best

    try:
        return solve(sum(bits.values()), sum(1 << i for i in ports) if paired else 0)
    finally:
        solve.cache_clear()


def minimum_connections(walk):
    """Minimize products among positive group/overlay/connection expressions."""
    labels = _frame(walk, 20)
    peels, arcs = _peel(walk, labels)
    count, core = _cover(arcs, _maximal_boxes(arcs))
    blocks = []
    for p in peels:
        blocks.extend((((p.center,), p.neighbors), (p.neighbors, (p.center,))))
    blocks.extend(core)
    _, _, C = from_operator(walk.term.operator)
    term = reduce(add, (C(*s)*C(*t) for s, t in blocks))
    if not context_equal(term, walk.term) or count_products(term) != 2*len(peels)+count:
        raise ArithmeticError("Connection count or open graph changed")
    return Minimum(term, tuple(blocks), peels)


def minimum_hub_tree(walk):
    """Minimize expression_cost in the symmetric hub form, including all ports."""
    rest = _frame(walk, 15)[1:]
    edges = {(i, j) for i, j in walk.arcs if 1 < i < j}
    score, blocks = _cover(edges, _hub_boxes(walk, rest), rest)
    exposed = {i for left, _ in blocks for i in left}
    repair = tuple(i for i in rest if i not in exposed)
    I, _, C = from_operator(walk.term.operator)
    middle = [C(*s)*C(*t)*C(*s) for s, t in blocks]
    if repair:
        middle.append(C(*repair))
    hub = C(1, I)
    term = hub * reduce(add, middle) * hub
    if not context_equal(term, walk.term) or expression_cost(term) != score+6:
        raise ArithmeticError("Tree cost or open graph changed")
    return Minimum(term, blocks, repair=repair)


def main():
    w = network(12)
    arrows = minimum_connections(w)
    compact = minimum_hub_tree(w)
    print("Original products and cost", count_products(w.term), expression_cost(w.term))
    print("Successive unit blocks", tuple(p.unit for p in arrows.peels))
    print("Minimum products", arrows.products)
    print("Hub form products and cost", compact.products, compact.cost)
    print(compact.term)
    print("Same graph and exposed ports", context_equal(w.term, compact.term))


if __name__ == "__main__":
    main()
