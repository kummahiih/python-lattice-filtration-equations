"""CCIV. Real category terms for the labelled agreement examples.

Run with python paper/category-equations/api_roots.py after installing the
repository. The independent graph and margin controls live in root_replay.py.
"""
from itertools import product

from lattice_filtration_equations.categorical_foundations import Frame, State
from lattice_filtration_equations.discard_roots import (
    ForcedRoot, compile_roots, meet, seal, two_roots,
)
from lattice_filtration_equations.graph_completion import framed_gram
from lattice_filtration_equations.optional_factor_examples import optional_product
from lattice_filtration_equations.semantics import context_equal

from lattice_filtration_equations.component_roots import fiber_equation
from replay import determinant, probe_signature, states

from root_replay import (
    assignments, check, fibers, sieve, subsets,
)


def prefix_check():
    """A distinct chain of steps for each child, before fixing any margins."""
    graph = sieve(30)
    steps = [(j, k) for j in graph for k in range(1, len(graph[j]))]
    frame = Frame(steps)
    c, full = frame.C, frame.C(*steps)
    path = c()
    for j, k in steps:
        if k > 1:
            path = path + c((j, k-1)) * c((j, k))
    closed = seal(frame, path)
    decoded = []
    for selection in subsets(steps):
        x = c(*selection)
        if context_equal(meet((full - x) * x, closed), c()):
            decoded.append(frozenset((options[sum(m == j for m, _ in selection)], j)
                                     for j, options in graph.items()))
    check(len(decoded) == 384 and set(decoded) == set(assignments(graph)), steps)


def context_check():
    """Compare every ternary reading with the independent set calculation."""
    frame = Frame("abc")
    sides = [optional_product(frame, tuple(a for a in frame.labels if a != i) * 2)
             for i in frame.labels]
    total = 0
    for support, edges in states(frame.labels):
        term = frame.term(State(support, support, edges, True))
        expected = probe_signature((support, edges), frame.labels)
        for (left, right), value in zip(product(sides, repeat=2), expected, strict=True):
            result = left * term * right
            state = frame.state(result)
            check(state.passes and state.sources == state.sinks, state)
            labels = sorted(state.sources)
            measured = determinant(framed_gram(result, labels, labels))
            check(measured == value, (state, measured, value))
            total += 1
    check(total == 5103, total)


def main():
    for n in (2, 3):
        frame, equation = fiber_equation(sieve(n), ())
        check(not frame.labels and context_equal(equation(()), frame.C()), n)

    graph = sieve(12)
    total = 0
    for family in fibers(graph):
        frame, equation = fiber_equation(graph, next(iter(family)))
        c = frame.C
        a, b = min(family, key=sorted), max(family, key=sorted)
        check(len(family) <= 2, family)
        for selection in subsets(frame.labels):
            wanted = frozenset(selection) in family
            out = equation(selection)
            pair = two_roots(frame, c(*selection), c(*a), c(*b))
            check(context_equal(out, c()) == wanted, selection)
            check(context_equal(pair, c()) == wanted, selection)
            total += 1
    check(total == 768, total)
    print("N=12, agreement equation and two-root rectangle agree on 768 selections")

    graph = sieve(18)
    rows = next(family for family in fibers(graph) if len(family) == 3)
    frame = Frame((p, j) for j, choices in graph.items() for p in choices)
    for build in (lambda: fiber_equation(graph, next(iter(rows))),
                  lambda: compile_roots(frame, rows)):
        try:
            build()
        except ForcedRoot as error:
            check(set(error.witnesses) == rows and error.forced not in rows, error)
        else:
            raise AssertionError("Expected an overlapping-cycle witness")
    print("N=18, both the cycle test and the root compiler reject the three assignments")
    prefix_check()
    print("N=30, one prerequisite arrow gives 384 distinct assignments")
    context_check()
    print("The 5103 optional-product readings match the independent calculation")


if __name__ == "__main__":
    main()
