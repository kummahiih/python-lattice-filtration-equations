"""Bounded equality saturation with optional geometric proposal rules."""
from dataclasses import dataclass
from typing import Any

from category_equations import Adder, CategoryOperations, Equal
from .semantics import context_equal, context_key
from .candidates import lattice_candidates, intersection_candidates
from .egraph import EGraph, NodeBudgetExceeded, RewriteWitness, expression_cost


@dataclass(frozen=True)
class SaturationResult:
    original: Any
    expression: Any
    original_cost: int
    cost: int
    rounds: int
    enodes: int
    eclasses: int
    created_enodes: int
    proposals: int
    geometric_proposals: int
    rejected_proposals: int
    stop_reason: str
    witnesses: tuple[RewriteWitness, ...]

    @property
    def savings(self):
        return self.original_cost - self.cost

    def verify(self):
        """Check each local equivalence and the final full-expression equality.

        These witnesses are an audit log of class merges, not a linear proof
        path. The final extraction witness certifies the whole expression.
        """
        try:
            if (type(self.witnesses) is not tuple or not self.witnesses
                    or any(type(w) is not RewriteWitness or not w.verify() for w in self.witnesses)
                    or any(type(x) is not int or x<0 for x in
                        (self.original_cost,self.cost,self.rounds,self.enodes,self.eclasses,
                         self.created_enodes,self.proposals,self.geometric_proposals,self.rejected_proposals))
                    or self.eclasses>self.enodes or self.enodes>self.created_enodes
                    or self.geometric_proposals>self.proposals or self.rejected_proposals>self.proposals
                    or type(self.stop_reason) is not str
                    or self.stop_reason not in ("round_budget","fixed_point","node_budget")):
                return False
            last=self.witnesses[-1]
            return (last.rule=="extraction"
                    and context_equal(last.before,self.original)
                    and context_equal(last.after,self.expression)
                    and expression_cost(last.before)==self.original_cost
                    and expression_cost(last.after)==self.cost
                    and context_equal(self.expression,self.original)
                    and expression_cost(self.expression)==self.cost
                    and expression_cost(self.original)==self.original_cost
                    and self.cost<=self.original_cost)
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError):
            return False


def _binary(term, op):
    p = term.processed_term
    if p is not None and p.operation == op:
        return p.sink, p.source
    return None


def _ordinary(term, I, O, C):
    """Algebraic rules on a concrete e-node instantiation."""
    add, mul = CategoryOperations.ADD, CategoryOperations.ARROW
    discard = CategoryOperations.DISCARD
    # Reuse the upstream identity extraction/manipulation rules. All
    # proposals, including those from upstream, are checked contextually.
    proposed = Equal.identity_off(term, I)
    if proposed is not None:
        yield "identity-off", proposed
    parts = _binary(term, discard)
    if parts is not None:
        a, b = parts
        if b == O:
            yield "discard-zero", a
        if a == b:
            # Empty C has ordinary dispatch, unlike the literal O.
            yield "discard-self", C()
        left = _binary(a, discard)
        if left is not None:
            x, y = left
            yield "combine-discards", x - (y + b)
        return
    parts = _binary(term, add)
    if parts is not None:
        a, b = parts
        yield "add-commute", b + a
        if context_equal(a, b):
            yield "add-idempotent", a
        if a == O:
            yield "add-zero", b
        if b == O:
            yield "add-zero", a
        if type(a) is Adder and type(b) is Adder:
            yield "combine-adders", C(*(a._items | b._items))
        left, right = _binary(a, mul), _binary(b, mul)
        # Match x*y*z + x*z (either association, either summand order).
        for long, short in ((a, b), (b, a)):
            short_parts = _binary(short, mul)
            long_parts = _binary(long, mul)
            if short_parts is None or long_parts is None:
                continue
            x, z = short_parts
            l, r = long_parts
            head = _binary(l, mul)
            tail = _binary(r, mul)
            if head is not None and context_equal(head[0], x) and context_equal(r, z):
                yield "optional-middle", x * (head[1] + I) * z
            if tail is not None and context_equal(l, x) and context_equal(tail[1], z):
                yield "optional-middle", x * (tail[0] + I) * z
        if left is not None and right is not None:
            x, y = left
            u, v = right
            if x == u:
                yield "factor-left", x * (y + v)
            if y == v:
                yield "factor-right", (x + u) * y
    else:
        parts = _binary(term, mul)
        if parts is None:
            return
        a, b = parts
        if a == I:
            yield "identity-left", b
        if b == I:
            yield "identity-right", a
    op = add if _binary(term, add) is not None else mul
    combine = (lambda x, y: x + y) if op == add else (lambda x, y: x * y)
    left, right = _binary(a, op), _binary(b, op)
    if left is not None:
        x, y = left
        yield "associate-right", combine(x, combine(y, b))
    if right is not None:
        x, y = right
        yield "associate-left", combine(combine(a, x), y)


def saturate(term, mode="lattice", regularizer=1, max_rounds=8, max_nodes=2000,
             structural=False):
    """Optimize by adding verified equivalences, rebuilding and extracting.

    Modes: plain (ordinary local rules), intersection (plus all pairwise
    intersection proposals), lattice (plus canonical rank-two proposals),
    grouping (direct column signatures), collective (balanced four-row
    relations, at most 100 sign patterns per semantic signature).
    Geometry is applied once per distinct full semantic signature represented
    in the e-graph. Ordinary rules are evaluated on each node instantiated
    using its cheapest known children, so this is a bounded concrete-matching
    prototype, not complete e-matching or a global optimization guarantee.

    structural=True additionally uses the upstream structural diagram rule.
    It is opt-in to preserve the original comparison modes and traces.

    A too-small budget for the input raises NodeBudgetExceeded. Exhaustion
    during saturation returns a verified best-so-far result.
    """
    if type(structural) is not bool:
        raise ValueError("Expected Boolean structural option")
    if mode not in ("plain", "intersection", "lattice", "grouping", "collective"):
        raise ValueError("Unknown saturation mode")
    if type(max_rounds) is not int or max_rounds < 0:
        raise ValueError("max_rounds must be a nonnegative integer")
    if type(regularizer) is not int or regularizer <= 0:
        raise ValueError("regularizer must be a positive integer")
    graph = EGraph(term.operator, max_nodes)
    root = graph.add(term)
    proposals = geometric_proposals = rejected_proposals = rounds = 0
    geometry_seen = set()
    structural_seen = set()
    stop = "round_budget"

    def propose(owner, before, rule, after):
        nonlocal proposals, geometric_proposals, rejected_proposals
        proposals += 1
        if rule in ("lattice-factor", "collective-factor"):
            geometric_proposals += 1
        if not context_equal(before, after):
            rejected_proposals += 1
            return
        other = graph.add(after)
        graph.union(owner, other, rule, before, after)

    for _ in range(max_rounds):
        rounds += 1
        snapshot = graph.snapshot()
        choices = graph.extract_all()
        before_counts = (graph.created, len(graph.witnesses))
        try:
            # Snapshot concrete instantiations before any unions change the
            # class IDs in the extraction map.
            work = [(owner, graph.make_term(node, choices)) for node, owner in snapshot]
            # Try the root first: a complete semantic reconstruction can
            # succeed even if local saturation would exhaust the budget.
            if structural:
                work.sort(key=lambda item: graph.find(item[0]) != graph.find(root))
            for owner, expression in work:
                if structural:
                    key = context_key(expression)
                    if key not in structural_seen:
                        structural_seen.add(key)
                        candidate = Equal.factor_diagram(expression, graph.I, graph.O, graph.C)
                        if candidate is not None and expression_cost(candidate) <= expression_cost(expression):
                            propose(owner, expression, "structural-diagram", candidate)
                for rule, candidate in _ordinary(expression, graph.I, graph.O, graph.C):
                    propose(owner, expression, rule, candidate)
                key = context_key(expression)
                if mode == "plain" or key in geometry_seen:
                    continue
                geometry_seen.add(key)
                if mode in ("grouping", "collective"):
                    from .graph_relations import direct_grouping, collective_candidates
                    if mode == "grouping":
                        candidate = direct_grouping(expression, regularizer)
                        candidates = () if candidate is None else (candidate,)
                    else:
                        _, candidates = collective_candidates(expression, regularizer)
                    for candidate in candidates:
                        propose(owner, expression, mode + "-factor", candidate.result)
                else:
                    candidates = (lattice_candidates(expression, regularizer)
                                  if mode == "lattice" else
                                  intersection_candidates(expression, regularizer))
                    rule = "lattice-factor" if mode == "lattice" else "intersection-factor"
                    for candidate in candidates:
                        propose(owner, expression, rule, candidate.expression)
        except NodeBudgetExceeded:
            stop = "node_budget"
            graph.rebuild()
            break
        graph.rebuild()
        if before_counts == (graph.created, len(graph.witnesses)):
            stop = "fixed_point"
            break

    best = graph.extract(root)
    witnesses = tuple(graph.witnesses) + (RewriteWitness("extraction", term, best.expression),)
    result = SaturationResult(term, best.expression, expression_cost(term), best.cost,
                              rounds, graph.node_count, graph.class_count, graph.created,
                              proposals, geometric_proposals, rejected_proposals, stop, witnesses)
    if not result.verify():
        raise AssertionError("Saturation result failed semantic verification")
    return result
