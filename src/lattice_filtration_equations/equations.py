"""Graph encoding with the original python-category-equations library."""
from dataclasses import dataclass
from functools import reduce
from operator import mul, add
from typing import Any
from .filtration import Stage


@dataclass(frozen=True)
class FiltrationEquations:
    chain: Any
    adjacent: Any
    transitive: Any
    chain_edges: frozenset[tuple[str, str]]
    adjacent_edges: frozenset[tuple[str, str]]
    transitive_edges: frozenset[tuple[str, str]]
    stages: dict[str, Stage]


def filtration_equations(stages: tuple[Stage, ...]) -> FiltrationEquations:
    """Compile the filtration into chain, adjacent and strict inclusion terms.

    The terms are real category_equations expressions. The callback evaluates
    their edges. With labels L0 through Lk, chain exposes sinks {L0} and
    sources {Lk}; adjacent and transitive expose sinks L0 through L(k-1)
    and sources L1 through Lk (upstream property names). Chain and adjacent
    agree on edges but are not contextually equal for k > 1. Transitive
    contains every strict inclusion edge, not just the consecutive ones.
    """
    from category_equations import from_operator

    if len(stages) < 2 or stages[0].rank != 0:
        raise ValueError("Expected a nonempty filtration starting at rank zero")
    if any(a.rank >= b.rank or b.basis[:a.rank] != a.basis
           for a, b in zip(stages, stages[1:])):
        raise ValueError("Expected strictly nested prefix bases")
    labels = tuple(f"L{i}" for i in range(len(stages)))
    edges: set[tuple[str, str]] = set()

    def connect(source, sink):
        edges.add((source, sink))

    I, O, C = from_operator(connect)
    terms = [C(label) for label in labels]
    chain = reduce(mul, terms)
    adjacent = reduce(add, (a * b for a, b in zip(terms, terms[1:])))
    transitive = reduce(add, (terms[i] * terms[j] for i in range(len(terms))
                              for j in range(i + 1, len(terms))))

    def evaluate(term):
        edges.clear()
        term.evaluate()
        return frozenset(edges)

    return FiltrationEquations(chain, adjacent, transitive, evaluate(chain),
                               evaluate(adjacent), evaluate(transitive),
                               dict(zip(labels, stages)))
