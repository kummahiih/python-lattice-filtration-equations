"""Run from the repository root with its pinned dependency installed.

The graph describes mathematical relationships. The separate shell check
uses the actual restricted Gram matrices from chapter CLIII.
"""
from category_equations import from_operator


def diagram(expanded=False):
    edges = set()
    _, _, C = from_operator(lambda a, b: edges.add((a, b)))
    P, Q, R, I, H, T = (C(x) for x in "PQRIHT")
    left = P + Q if expanded else C("P", "Q")
    right = I + H if expanded else C("I", "H")
    term = left * R * right * T
    term.evaluate()
    return edges, set(term.sinks), set(term.sources)


def check_diagram():
    expected = {("P", "R"), ("Q", "R"), ("R", "I"), ("R", "H"),
                ("I", "T"), ("H", "T")}
    for expanded in (False, True):
        if diagram(expanded) != (expected, {"P", "Q"}, {"T"}):
            raise AssertionError("Edges or external interfaces changed")
    return sorted(expected)


def check_shells():
    from lattice_filtration_equations.agreement_filtration import (
        agreement_filtration, compare_inherited, reversal_example,
    )
    from lattice_filtration_equations.theta_cosets import coset_shell_counts
    from lattice_filtration_equations.transformations import Lattice, matmul, transpose

    flag = agreement_filtration(reversal_example())
    inherited = compare_inherited(flag)
    if not (flag.verify() and inherited.verify()):
        raise AssertionError("Invalid flag certificate")
    b = next(s for s in inherited.stages if s.rank == 1).kernel.columns
    gram = flag.domain.inclusion.source.gram
    line = Lattice("inherited", matmul(transpose(b), matmul(gram, b)))
    lattices = (flag.stages[0].inclusion.source, line, flag.stages[-1].inclusion.source)
    result = [coset_shell_counts(lattice, (0,) * lattice.rank, 13)
              for lattice in lattices]
    if result != [{0: 1, 9: 2}, {0: 1, 13: 2}, {0: 1, 9: 2, 13: 2}]:
        raise AssertionError("Unexpected shell counts through squared norm 13")
    return result


def overview():
    """Each edge means 'supplies data or structure to' in the selected examples."""
    edges = set()
    _, _, C = from_operator(lambda a, b: edges.add((a, b)))
    graph = (
        C("Gram") * C("norms", "duality", "slopes")
        + C("norms") * C("minima", "shells")
        + C("duality") * C("Gaussian estimates", "shell bounds")
        + C("slopes") * C("canonical flag", "tensor bounds")
        + C("typed maps") * C("path pairs") * C("agreement")
        + C("agreement") * C("intrinsic flag", "inherited flag", "congruences")
        + C("canonical flag") * C("inherited flag")
        + C("prescribed flag", "slopes") * C("index optimization")
        + C("congruences") * C("coincidence lattices") * C("moire")
        + C("shell bounds", "cosets") * C("shifted shells")
        + C("intrinsic flag", "inherited flag") * C("stage shells")
        + C("stage shells", "shells", "shifted shells") * C("theta coefficients")
    )
    graph.evaluate()
    return sorted(edges)


if __name__ == "__main__":
    print(check_diagram())
    for name, shells in zip(("Intrinsic", "Inherited", "Plane"), check_shells()):
        print(name, {int(q): n for q, n in shells.items()})
    for source, target in overview():
        print(source, "->", target)
