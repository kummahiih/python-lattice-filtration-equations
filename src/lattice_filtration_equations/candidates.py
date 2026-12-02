"""First experiment: exact rank-two filtration proposes graph rewrites."""
from dataclasses import dataclass
from functools import reduce
from itertools import combinations
from operator import add
from typing import Any, Hashable

from .embedding import embed_equation, _order
from .filtration import Stage, canonical_filtration
from .semantics import context_equal, check_atom


@dataclass(frozen=True)
class FactorCandidate:
    rows: tuple[Hashable, Hashable]
    shared: frozenset[Hashable]
    gram: tuple[tuple[int, int], tuple[int, int]]
    filtration: tuple[Stage, ...] | None
    expression: Any
    original_cost: int
    candidate_cost: int

    @property
    def savings(self) -> int:
        """Printed-character cost reduction, not runtime or optimality."""
        return self.original_cost - self.candidate_cost


def _candidates(term, regularizer, guided):
    from category_equations import from_operator

    embedding = embed_equation(term, regularizer)
    if not embedding.rows:
        return
    I, O, C = from_operator(term.operator)
    for endpoint in term.sinks | term.sources:
        check_atom(endpoint, term.operator)
    for edge in term.operations:
        check_atom(edge.source, term.operator)
        check_atom(edge.sink, term.operator)
    rows, neighborhoods = embedding.rows, embedding.neighborhoods

    def row(i, ns):
        return C(rows[i]) * C(*_order(ns))

    def boundary(sinks, sources):
        # C(S)*O exposes only sinks; O*C(T) exposes only sources.
        pieces = []
        if sinks:
            pieces.append(C(*_order(sinks)) * O)
        if sources:
            pieces.append(O * C(*_order(sources)))
        return reduce(add, pieces) if pieces else None

    def repair(expression):
        extra = boundary(expression.sinks - term.sinks,
                         expression.sources - term.sources)
        if extra is not None:
            expression = expression - extra
        missing = boundary(term.sinks - expression.sinks,
                           term.sources - expression.sources)
        if missing is not None:
            expression = expression + missing
        return expression

    original_cost = len(str(term))
    for i, j in combinations(range(len(rows)), 2):
        shared = neighborhoods[i] & neighborhoods[j]
        if not shared:
            continue
        gram = embedding.pair_gram(i, j)
        stages = None
        if guided:
            stages = canonical_filtration(gram)
            if (len(stages) != 3 or stages[1].rank != 1
                    or stages[1].basis[0] not in ((1, -1), (-1, 1))):
                continue

        pieces = [C(rows[i], rows[j]) * C(*_order(shared))]
        for k, ns in enumerate(neighborhoods):
            residual = ns - shared if k in (i, j) else ns
            if residual:
                pieces.append(row(k, residual))
        expression = repair(reduce(add, pieces))

        # The graph equation library is the semantic oracle. A geometry
        # heuristic is never sufficient to establish symbolic equality.
        if not context_equal(expression, term):
            raise AssertionError("Candidate failed graph-semantic verification")
        yield FactorCandidate((rows[i], rows[j]), shared, gram, stages,
                              expression, original_cost, len(str(expression)))


def lattice_candidates(term, regularizer: int = 1):
    """Propose pairwise factorizations with a canonical difference line.

    Each candidate is verified against the complete original equation,
    including exposed sinks and sources, repaired using O and subtraction.
    Candidates need not be cheaper
    under the reported cost; the caller can decide whether to use them.
    """
    return tuple(_candidates(term, regularizer, guided=True))


def intersection_candidates(term, regularizer: int = 1):
    """Control: propose every nonempty pairwise neighborhood intersection.

    Uses the same construction, verifier and cost, but no lattice solver.
    """
    return tuple(_candidates(term, regularizer, guided=False))
