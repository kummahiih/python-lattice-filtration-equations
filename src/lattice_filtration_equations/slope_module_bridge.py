"""XLII: coordinate invariance checks for the Euclidean/module bridge."""

from dataclasses import dataclass
from itertools import accumulate

from category_equations import from_operator
from .semantics import context_equal
from .slope_threshold_projection import orthogonal_cut
from .transformations import Lattice, LatticeMap


def coordinate_closure(action, seed):
    """Least forward-invariant *coordinate span* via frozen support edges."""
    if action.source != action.target:
        raise ValueError("Expected an endomorphism")
    seed = tuple(seed)
    n = action.source.rank
    if any(type(j) is not int or not 0 <= j < n for j in seed):
        raise ValueError("Expected in-range coordinate axes")
    _, O, C = from_operator(lambda a, b: None)
    sources, targets = (tuple(f"{tag}:{j}" for j in range(n)) for tag in ("in", "out"))
    index = dict(zip(targets, range(n)))
    successors = tuple(tuple(i for i in range(n) if action.matrix[i][j]) for j in range(n))

    def row(j):
        return O * (C(sources[j]) * C(*(targets[i] for i in successors[j]))) * O

    total = C()
    for j in range(n):
        if successors[j]:
            total = total + row(j)
    seen = set(seed)
    while True:
        inactive, active = C(), C()
        for j in range(n):
            if successors[j]:
                if j in seen:
                    active = active + row(j)
                else:
                    inactive = inactive + row(j)
        remaining = total - inactive
        if not context_equal(remaining, active):
            raise ArithmeticError("Frozen support routing changed the boundary")
        next_seen = seen | {index[e.sink] for e in remaining.operations}
        conventional = seen | {i for j in seen for i in successors[j]}
        if next_seen != conventional:
            raise ArithmeticError("Coordinate closure disagrees with direct traversal")
        if next_seen == seen:
            return tuple(sorted(seen))
        seen = next_seen


@dataclass(frozen=True)
class ModuleExample:
    euclidean_ranks: tuple
    module_ranks: tuple
    cutoff: tuple
    one_line_completion: tuple
    isometry: bool


def gaussian_example():
    exponents = (0, 0, 2, 2)
    M = Lattice("Z[i]^2", tuple(tuple(2**e if i == j else 0 for j in range(4))
                                 for i, e in enumerate(exponents)))
    i_action = LatticeMap(M, M, ((0, -1, 0, 0), (1, 0, 0, 0),
                                 (0, 0, 0, -1), (0, 0, 1, 0)))
    minus_identity = tuple(tuple(-int(i == j) for j in range(4)) for i in range(4))
    if not i_action.is_isometric_isomorphism or i_action.then(i_action).matrix != minus_identity:
        raise ArithmeticError("The generator does not give a Gaussian module lattice")
    F = orthogonal_cut(exponents, 0).largest
    ranks = (0, *accumulate((len(F), 4-len(F))))
    if coordinate_closure(i_action, F) != F:
        raise ArithmeticError("The full canonical term is not invariant")
    return ModuleExample(ranks, tuple(r//2 for r in ranks), F,
                         coordinate_closure(i_action, (0,)), True)


def nonunit_control():
    """Multiplication by sqrt(-5) preserves the ring, not the first cut."""
    M = Lattice("Z[sqrt(-5)]", ((2, 0), (0, 10)))
    action = LatticeMap(M, M, ((0, -5), (1, 0)))
    if action.pullback() != tuple(tuple(5*x for x in row) for row in M.gram):
        raise ArithmeticError("Unexpected norm scaling")
    return action.is_isometric_isomorphism, coordinate_closure(action, (0,))


def example_10_2():
    """The paper's orthogonal example, cut at each distinct slope."""
    exponents = (-4, 0, 0, 2)
    return ((), *(orthogonal_cut(exponents, t).largest for t in (4, 0, -2)))


def main():
    print("Gaussian orthogonal blocks:", gaussian_example())
    print("Nonunit control:", nonunit_control())
    print("Example 10.2 cuts:", example_10_2())


if __name__ == "__main__":
    main()
