"""CCIV. Real category terms for the labelled agreement examples.

Run with python paper/category-equations/api_roots.py after installing the
repository. The independent graph and margin controls live in root_replay.py.
"""
from itertools import combinations, product

from lattice_filtration_equations.categorical_foundations import Frame, State
from lattice_filtration_equations.discard_roots import (
    ForcedRoot, compile_roots, delta, meet, seal, two_roots,
)
from lattice_filtration_equations.graph_completion import framed_gram
from lattice_filtration_equations.optional_factor_examples import optional_product
from lattice_filtration_equations.semantics import context_equal

from replay import determinant, probe_signature, states

from root_replay import (
    assignments, check, fibers, residual_cycles, sieve, subsets,
)


def fiber_equation(eligible, base):
    """Compile the equation from one feasible base, without a table of roots.

    Labels are eligible (parent, child) pairs. The returned function takes
    a selection, rejecting any coordinates outside this finite frame.
    """
    base = frozenset(base)
    if {j for _, j in base} != set(eligible) or len(base) != len(eligible):
        raise ValueError("Expected one parent per child")
    labels = [(p, j) for j, choices in eligible.items() for p in choices]
    if not base.issubset(labels):
        raise ValueError("Ineligible parent")
    frame = Frame(labels)
    c = frame.C
    cycles = residual_cycles(eligible, base)
    for left, right in combinations(cycles, 2):
        if left & right:
            raise ForcedRoot((base, base ^ left, base ^ right), base ^ (left & right))
    full = c(*labels)
    initial = c(*base)
    free = c(*frozenset().union(*cycles))
    path = c()
    for cycle in cycles:
        order = [label for label in labels if label in cycle]
        for u, v in zip(order, order[1:] + order[:1]):
            path = path + c(u) * c(v)
    closed = seal(frame, path)

    def evaluate(selection):
        selection = frozenset(selection)
        if not selection <= frame.universe:
            raise ValueError("Label outside frame")
        y = delta(c(*selection), initial)
        fixed = y - free
        return meet((full - y) * y, closed) + seal(frame, fixed * fixed)

    return frame, evaluate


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
