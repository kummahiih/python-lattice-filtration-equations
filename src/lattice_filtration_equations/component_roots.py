"""CCV. Compile one feasible labelled fibre on incidence bits.

The sieve needs only SCC sizes and internal arc counts to decide. A local
DFS extracts certificates and handles more general eligibility maps too.
The independent root_replay module is never imported here.
"""
from collections import deque
from dataclasses import dataclass
from math import isqrt

from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.discard_roots import ForcedRoot, delta, meet, seal


def prime_eligibility(n):
    """List each active prime at all its composite multiples, including 2p."""
    if type(n) is not int or n < 2:
        raise ValueError("Expected an integer cutoff >= 2")
    limit = isqrt(n)
    marked = bytearray(limit + 1)
    columns = {}
    for p in range(2, limit + 1):
        if marked[p]:
            continue
        for j in range(p * p, limit + 1, p):
            marked[j] = 1
        for j in range(2 * p, n + 1, p):
            columns.setdefault(j, []).append(p)
    return {j: tuple(options) for j, options in columns.items()}


def _components(out):
    """Iterative Kosaraju. Keep the first DFS tree and finish ranks."""
    reverse = {p: [] for p in out}
    for arcs in out.values():
        for p, _, q in arcs:
            reverse[q].append(p)
    tree = {}
    rank = {}
    for root in out:
        if root in tree:
            continue
        tree[root] = None
        stack = [(root, iter(out[root]))]
        while stack:
            p, edges = stack[-1]
            arc = next(edges, None)
            if arc is None:
                rank[p] = len(rank)
                stack.pop()
            elif arc[2] not in tree:
                q = arc[2]
                tree[q] = arc
                stack.append((q, iter(out[q])))

    seen = set()
    for root in reversed(rank):
        if root in seen:
            continue
        seen.add(root)
        todo = [root]
        group = []
        while todo:
            p = todo.pop()
            group.append(p)
            for q in reverse[p]:
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
        yield frozenset(group), tree, rank


def _lift(arcs):
    return frozenset((v, j) for p, j, q in arcs for v in (p, q))


def _reject(base, left, right):
    raise ForcedRoot((base, base ^ left, base ^ right), base ^ (left & right))


def _fundamental(back, tree):
    """One back arc plus the tree path from its head to its tail."""
    p, _, q = back
    cycle = [back]
    while p != q:
        arc = tree[p]
        cycle.append(arc)
        p = arc[0]
    return _lift(cycle)


def _return_cycle(arc, group, out):
    """Complete an internal arc by one simple return path in its SCC."""
    end, _, start = arc
    pred = {start: None}
    todo = deque([start])
    while end not in pred:
        for edge in out[todo.popleft()]:
            v = edge[2]
            if v in group and v not in pred:
                pred[v] = edge
                todo.append(v)
    cycle = [arc]
    while end != start:
        edge = pred[end]
        cycle.append(edge)
        end = edge[0]
    return cycle


def _branching(group, arcs, out, tree, rank, base):
    """Extract one obstruction, or disjoint cycles outside the sieve case."""
    for arc in arcs:
        p, _, q = arc
        if tree[q] != arc and rank[p] > rank[q]:
            # Forward/cross arc. Its cycle has a back arc but is not fundamental.
            cycle = _return_cycle(arc, group, out)
            back = next(e for e in cycle if rank[e[0]] < rank[e[2]])
            _reject(base, _lift(cycle), _fundamental(back, tree))

    # Only tree and back arcs remain. Every simple cycle is fundamental.
    # Charge each completed lift to fresh labels, stopping on the first reuse.
    owner = {}
    blocks = []
    for arc in arcs:
        if rank[arc[0]] < rank[arc[2]]:
            block = _fundamental(arc, tree)
            for label in block:
                if label in owner:
                    _reject(base, owner[label], block)
                owner[label] = block
            blocks.append(block)
    return blocks


def _balanced_sum(terms, zero):
    """Avoid copying every growing prefix in the eager category backend."""
    while len(terms) > 1:
        terms = [terms[i] + terms[i + 1] if i + 1 < len(terms) else terms[i]
                 for i in range(0, len(terms), 2)]
    return terms[0] if terms else zero


@dataclass(frozen=True)
class Program:
    labels: tuple
    base: frozenset
    components: tuple
    blocks: tuple
    universe: frozenset
    free: frozenset

    @property
    def gram_diagonal(self):
        """Squared lengths in block order, without allocating a dense Gram."""
        return tuple(map(len, self.blocks))

    def _checked(self, selection):
        selected = frozenset(selection)
        if not selected <= self.universe:
            raise ValueError("Label outside frame")
        return selected

    def accepts(self, selection):
        """Linear membership test even when the ordinary term would be dense."""
        changed = self.base ^ self._checked(selection)
        return changed <= self.free and all(
            block.isdisjoint(changed) or block <= changed for block in self.blocks
        )

    def equation(self, *, sparse=True):
        """Return frame and a real ordinary term evaluator on flat selections.

        sparse=False preserves the draft's full failure relation as well as
        its roots. The sparse variant uses the same frame and the same roots.
        """
        frame = Frame(self.labels)
        c = frame.C
        initial, free = c(*self.base), c(*self.free)
        full = c(*self.labels)
        marker = c(*self.labels[:1])
        owner = {label: i for i, block in enumerate(self.blocks) for label in block}
        orders = [[] for _ in self.blocks]
        for label in self.labels:
            if label in owner:
                orders[owner[label]].append(label)
        arrows = [c(u) * c(v) for row in orders
                  for u, v in zip(row, row[1:] + row[:1])]
        closed = seal(frame, _balanced_sum(arrows, c()))

        def evaluate(selection):
            y = delta(c(*self._checked(selection)), initial)
            fixed = y - free
            if sparse:
                off = free - y
                cut = off * (free - off)
                bad = fixed * marker
            else:
                cut = (full - y) * y
                bad = fixed * fixed
            return meet(cut, closed) + seal(frame, bad)

        return frame, evaluate


def _contract(eligible, base):
    """Retain the child label on every residual arc, including parallel copies."""
    base = frozenset(base)
    chosen = {j: p for p, j in base}
    if len(chosen) != len(base) or chosen.keys() != eligible.keys():
        raise ValueError("Expected one parent per child")
    labels = []
    out = {}
    for j, options in eligible.items():
        p = chosen[j]
        seen = set()
        for q in options:
            if q in seen:
                raise ValueError("Duplicate eligible incidence")
            seen.add(q)
            labels.append((q, j))
            out.setdefault(q, [])
            if q != p:
                out.setdefault(p, []).append((p, j, q))
        if p not in seen:
            raise ValueError("Ineligible parent")

    return labels, base, out


def _parts(out):
    for group, tree, rank in _components(out):
        internal = [e for p in group for e in out[p] if e[2] in group]
        yield group, internal, tree, rank


def sieve_decision(n, base):
    """Theorem 3, decision only. Generate the sieve to guarantee semicompleteness."""
    _, _, out = _contract(prime_eligibility(n), base)
    return all(len(group) == 1 or (len(group) in (2, 3) and len(group) == len(arcs))
               for group, arcs, _, _ in _parts(out))


def compile_fiber(eligible, base):
    """One selected incidence per child. Parent totals are those of base."""
    labels, base, out = _contract(eligible, base)
    components, blocks = [], []
    for group, internal, tree, rank in _parts(out):
        components.append(group)
        if len(group) == 1:
            continue
        if len(internal) == len(group):
            # Strong and one outgoing arc per vertex. In the sieve, size 2 or 3.
            blocks.append(_lift(internal))
        else:
            blocks.extend(_branching(group, internal, out, tree, rank, base))

    free = frozenset(label for block in blocks for label in block)
    return Program(tuple(labels), base, tuple(components), tuple(blocks),
                   frozenset(labels), free)


def compile_sieve(n, base):
    """Use the exact prime eligibility of CCIV, without trial division."""
    return compile_fiber(prime_eligibility(n), base)


def fiber_equation(eligible, base):
    """Drop-in replacement, including the draft's output on nonroots."""
    return compile_fiber(eligible, base).equation(sparse=False)
