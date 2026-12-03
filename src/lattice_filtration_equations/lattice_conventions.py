"""LII draft: integral lattice, metric dual, and relative form conventions."""

from dataclasses import dataclass
from fractions import Fraction as F

from category_equations import from_operator
from .degree_laws import index_identity
from .semantics import context_equal
from .transformations import Lattice, LatticeMap, change_basis, matmul


def off_diagonal(gram):
    """Use a frozen residual to find represented cross-pairings."""
    _, O, C = from_operator(lambda a, b: None)
    all_edges, diagonal, cross = C(), C(), C()
    for i, row in enumerate(gram):
        for j, value in enumerate(row):
            if value:
                edge = O * (C(f"left:{i}") * C(f"right:{j}")) * O
                all_edges = all_edges + edge
                if i == j:
                    diagonal = diagonal + edge
                else:
                    cross = cross + edge
    residual = all_edges - diagonal
    if not context_equal(residual, cross):
        raise ArithmeticError("Cross-pairing residual changed the frame")
    return tuple(sorted((e.source, e.sink) for e in residual.operations))


@dataclass(frozen=True)
class IntegralWitness:
    gram_det: F
    dual_gram: tuple
    dual_index: int
    rank_set_index: int
    rank_set_max_norm_sq: F
    cross_support: tuple
    same_control_support: bool
    control_dual_index: int
    control_adapted_gram: tuple


def integral_witness():
    x = Lattice("X", ((2, 1), (1, 2)))
    dual = x.dual()
    inclusion = LatticeMap(x, dual, x.gram)
    if not inclusion.is_isometric_embedding:
        raise ArithmeticError("The inclusion must preserve the original metric")
    dual_index, _, _ = index_identity(inclusion)
    family = ((2, 0), (0, 1))
    # A full-rank set need not generate the ambient lattice.
    sourced = Lattice("span of supplied full-rank set", ((8, 2), (2, 2)))
    factor = LatticeMap(sourced, x, family)
    family_index, _, _ = index_identity(factor)

    ctrl = Lattice("H", ((2, 1), (1, 1)))
    ctrl_index, _, _ = index_identity(LatticeMap(ctrl, ctrl.dual(), ctrl.gram))
    b = change_basis(ctrl, ((1, 0), (-1, 1)), "orthogonal basis")
    cross = off_diagonal(x.gram)
    return IntegralWitness(x.det_squared, dual.gram, dual_index, family_index,
                           max(factor.pullback()[i][i] for i in range(2)),
                           cross, cross == off_diagonal(ctrl.gram),
                           ctrl_index, b.source.gram)


def relative_witness():
    """For S=((2,1),(1,2)) and b=I, certify the relative eigenvalues."""
    S = Lattice("weighting form", ((2, 1), (1, 2)))
    relative = S.dual().gram  # S^{-1}b here because b=I.
    columns = ((1, 1), (-1, 1))
    diagonal = ((F(1), F(0)), (F(0), F(1, 3)))
    if matmul(relative, columns) != matmul(columns, diagonal):
        raise ArithmeticError("Incorrect relative eigenvectors")
    # S-b = vv^T for v=(1,1), and k is a nonzero null vector.
    delta = tuple(tuple(S.gram[i][j]-int(i == j) for j in range(2)) for i in range(2))
    k = (1, -1)
    if delta != ((1, 1), (1, 1)) or matmul(delta, tuple((v,) for v in k)) != ((0,), (0,)):
        raise ArithmeticError("Incorrect semidefinite witness")
    return (sum(diagonal[i][i] for i in range(2)), diagonal[0][0], k)


if __name__ == "__main__":
    print(integral_witness())
    print("Relative trace, norm, and zero direction of S-b:", relative_witness())
