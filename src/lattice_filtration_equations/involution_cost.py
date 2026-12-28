"""Rank and index of a list followed by its involutive translate.

Input rows are vectors of a rational space in an integral lattice basis.
The involution acts on columns. The diagram lives on the coefficients
of the list, with a separate standard metric on that copy of Z^k.
"""
from dataclasses import dataclass
from fractions import Fraction

from sympy import Matrix

from .advanced_examples import matmul, transpose
from .dual_examples import determinant, inverse
from .glue_extension import canonical_ranks
from .local_degrees import _hnf, _sum
from .saturated_agreement import integral_kernel
from .shared_obstructions import Extension, _clear, extension
from .transformations import (Lattice, LatticeMap, TransformationDiagram,
                              exact_matrix, identity_matrix)


def _kernel(a, k):
    """Project {u : A u integral} onto its first k coordinates.

    With A=B/d, take the saturated kernel of [B | -dI] and project
    its generators. The image contains d Z^k, so HNF has full rank.
    """
    d, b = _clear(a)
    equations = tuple(row + tuple(-d if i == j else 0 for j in range(len(b)))
                      for i, row in enumerate(b))
    return _hnf(integral_kernel(equations, len(equations[0])).columns[:k])


def _diagram(bases):
    spaces = {name: Lattice(name, matmul(transpose(b), b)) for name, b in bases.items()}

    def inclusion(i, j):
        return LatticeMap(spaces[i], spaces[j], matmul(inverse(bases[j]), bases[i]))

    # K ⊆ P,N ⊆ S ⊆ T ⊆ A. Check separately that 2T ⊆ S.
    twice = tuple(tuple(2*x for x in row) for row in bases["T"])
    LatticeMap(spaces["T"], spaces["S"], matmul(inverse(bases["S"]), twice))
    return TransformationDiagram(inclusion(i, j) for i, j in
                                 ("KP", "KN", "PS", "NS", "ST", "TA", "KA"))


@dataclass(frozen=True)
class InvolutionCost:
    """The target enlargement and the diagram of coefficient kernels."""
    move: Extension
    diagram: TransformationDiagram

    @property
    def gain(self):
        return self.move.gain

    @property
    def old_index(self):
        return self.move.before.index

    @property
    def index(self):
        """Marginal index [A:T] of the second block."""
        return self.move.index

    @property
    def sum_index(self):
        """Index [A:S] from the two sign kernels."""
        return int(abs(determinant(self.diagram.path("S", "T", "A").matrix)))

    @property
    def dyadic_defect(self):
        """Order of T/S, an elementary abelian 2-group."""
        return self.sum_index // self.index

    def equation(self):
        """Check every parallel path as an integral typed map."""
        C = self.diagram.C
        term = C("K") * (C("P") + C("N")) * C("S") * C("T") * C("A") + C("K") * C("A")
        if not self.diagram.check_commutes(term):
            raise ArithmeticError("The kernel inclusions do not commute")
        return term


def involution_cost(gram, action, rows):
    """Adjoin gX to X for an integral involution g and a nonempty list.

    K, P, N test integrality of X, (1+g)X, (1-g)X respectively.
    S=P+N and T tests whether gXa is integral modulo all Xb.
    No isometry assumption is needed for either index calculation.
    """
    base = Lattice("L", gram)
    g = LatticeMap(base, base, action)
    if g.then(g) != LatticeMap.identity(base):
        raise ValueError("Expected an integral involution")
    rows = tuple(rows)
    k = len(rows)
    if not k:
        raise ValueError("Expected a nonempty list of vectors")
    x = transpose(exact_matrix(rows, k, base.rank))
    y = matmul(g.matrix, x)
    move = extension(base.gram, transpose(x), transpose(y))

    def signed(sign):
        return tuple(tuple(a + sign*b for a, b in zip(u, v)) for u, v in zip(x, y))

    plus, minus = signed(1), signed(-1)
    p, n = _kernel(plus, k), _kernel(minus, k)
    match = tuple(u + tuple(-a for a in v) for u, v in zip(y, x))
    diagram = _diagram({"K": _kernel(x, k), "P": p, "N": n, "S": _sum(p, n),
                        "T": _kernel(match, k), "A": identity_matrix(k)})
    result = InvolutionCost(move, diagram)
    # Over Q the two signed images lie in complementary eigenspaces.
    if (Matrix(plus).rank() + Matrix(minus).rank() != move.old_rank + move.gain
            or abs(determinant(diagram.path("K", "A").matrix)) != result.old_index
            or abs(determinant(diagram.path("T", "A").matrix)) != result.index):
        raise ArithmeticError("Coefficient and target calculations disagree")
    return result


def main():
    gram = identity_matrix(2)
    for action, row in ((((1, 0), (0, -1)), (Fraction(1, 5), 1)),
                        (((1, 0), (0, -1)), (Fraction(1, 5), Fraction(1, 5))),
                        (((0, 1), (1, 0)), (Fraction(1, 8), Fraction(3, 8)))):
        step = involution_cost(gram, action, [row])
        print(step.equation())
        print("gain, marginal index, sum index, canonical ranks:",
              step.gain, step.index, step.sum_index, canonical_ranks(step.move.after))


if __name__ == "__main__":
    main()
