"""Small repeatable CCV timings. No timing threshold is a correctness test."""
from itertools import combinations
from statistics import median
from timeit import repeat

from check_components import example_169
from lattice_filtration_equations.component_roots import compile_fiber, prime_eligibility
from lattice_filtration_equations.discard_roots import ForcedRoot
from root_replay import residual_cycles, check


def old(graph, base):
    cycles = residual_cycles(graph, base)
    return not any(a & b for a, b in combinations(cycles, 2))


def new(graph, base):
    try:
        compile_fiber(graph, base)
        return True
    except ForcedRoot:
        return False


def ms(call, number):
    return 1000 * median(repeat(call, number=number, repeat=5)) / number


if __name__ == "__main__":
    print("case,labels,closed,reference_ms,compiler_ms")
    for n in (12, 18, 169, 289, 361, 529):
        graph = prime_eligibility(n)
        base = frozenset((3 if j == 6 and n <= 18 else ps[0], j)
                         for j, ps in graph.items())
        if n == 169:
            graph, base = example_169()
        result = old(graph, base)
        check(result == new(graph, base), n)
        a = ms(lambda: old(graph, base), 100 if n <= 18 else 1)
        b = ms(lambda: new(graph, base), 100)
        print(f"{n},{sum(map(len, graph.values()))},{result},{a:.4f},{b:.4f}")
