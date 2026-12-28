"""CCXXIV. New rational directions and their relative integral obstructions.

Input rows give vectors in the basis of L. Typed inclusions act on columns.
No logarithms or enumeration of finite quotient groups are needed.
"""
from dataclasses import dataclass
from math import lcm, prod

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import invariant_factors

from .advanced_examples import matmul
from .glue_extension import Enlargement
from .saturated_agreement import integral_kernel
from .transformations import (Lattice, LatticeMap, TransformationDiagram,
                              exact_matrix, identity_matrix)


def _clear(rows):
    d = lcm(*(x.denominator for row in rows for x in row))
    return d, tuple(tuple(int(d*x) for x in row) for row in rows)


def _factors(arrow):
    matrix = Matrix([[int(x) for x in row] for row in arrow.matrix])
    return tuple(abs(int(a)) for a in invariant_factors(matrix, domain=ZZ)
                 if abs(a) > 1)


@dataclass(frozen=True)
class Extension:
    """L ⊆ before ⊆ after, together with the rational quotient calculation."""
    before: Enlargement
    after: Enlargement
    relative: LatticeMap
    old_rank: int
    gain: int
    projected_factors: tuple

    @property
    def factors(self):
        """Nonunit Smith factors of after / before, in divisibility order."""
        return _factors(self.relative)

    @property
    def index(self):
        return self.after.index // self.before.index

    @property
    def old_direction_index(self):
        return self.index // prod(self.projected_factors)

    @property
    def basis_bound(self):
        """Upper bound for any extension by just gain many rows of this block."""
        return prod(self.factors[-self.gain:]) if self.gain else 1

    def equation(self):
        """Triangle of inclusions. Verify the two routes as typed integral maps."""
        diagram = TransformationDiagram((self.before.inclusion, self.relative,
                                         self.after.inclusion))
        C = diagram.C
        term = C("L") * C("E") * C("F") + C("L") * C("F")
        if not diagram.check_commutes(term):
            raise ArithmeticError("The inclusion triangle does not commute")
        return term


def extension(gram, old, block):
    """Adjoin both lists in full, even rationally dependent vectors."""
    base = Lattice("L", gram)
    n = base.rank
    old, block = tuple(old), tuple(block)
    old = exact_matrix(old, len(old), n)
    block = exact_matrix(block, len(block), n)
    d, rows = _clear(old)
    before = Enlargement.from_generators(base, "E", d, rows)
    after = Enlargement.from_generators(base, "F", *_clear(old + block))
    relative = LatticeMap(before.lattice, after.lattice,
                          matmul(after.inclusion.matrix, before.basis))
    # A saturated basis of integral functions vanishing on the old rows
    # maps L onto Z^m. Its transpose is a row chart for the quotient.
    kernel = integral_kernel(rows, n)
    m = kernel.rank
    gain, projected = 0, ()
    if m and block:
        images = matmul(block, kernel.columns)
        gain = Matrix(images).rank()
        # This auxiliary coordinate metric is used only for the abstract group.
        quotient = Lattice("Q", identity_matrix(m))
        projected = _factors(Enlargement.from_generators(
            quotient, "Qnew", *_clear(images)).inclusion)
    result = Extension(before, after, relative, n-m, gain, projected)
    if (not relative.is_isometric_embedding
            or before.index * prod(result.factors) != after.index
            or result.index % prod(projected) or len(projected) > gain):
        raise ArithmeticError("Inconsistent relative index or quotient")
    return result


def select(gram, blocks, target):
    """Greedy independent family reaching at least target rank.

    Within each block use the first available independent rows in input
    order. Compare actual log index per dimension without rounding. Return
    triples of block number, retained row numbers and the relative extension.
    Ties go to the first block. This need not have optimal total cost.
    """
    base = Lattice("L", gram)
    if type(target) is not int or not 0 <= target <= base.rank:
        raise ValueError("Invalid target rank")
    menu = []
    for block in blocks:
        rows = tuple(block)
        menu.append(exact_matrix(rows, len(rows), base.rank))
    old, steps = (), []
    while len(old) < target:
        best = None
        for i, block in enumerate(menu):
            if not block:
                continue
            pivots = Matrix(old + block).T.rref()[1]
            keep = tuple(j - len(old) for j in pivots[len(old):])
            if not keep:
                continue
            chosen = tuple(block[j] for j in keep)
            move = extension(base.gram, old, chosen)
            if best is None or move.index**best.gain < best.index**move.gain:
                best = move
                winner = i, keep, move
                added = chosen
        if best is None:
            raise ValueError("Target rank is unreachable")
        steps.append(winner)
        old += added
    return tuple(steps)


def main():
    from fractions import Fraction
    gram = identity_matrix(2)
    x = Fraction(1, 5)
    for name, row in (("A", (x, 1)), ("B", (0, x))):
        move = extension(gram, [(x, 0)], [row])
        print(name, move.equation())
        print("rank gain, relative factors, total index:",
              move.gain, move.factors, move.after.index)
    menu = [[(x, 0)], [(0, x)], [(x, 1)]]
    print("chosen blocks and costs:", [(i, s.index) for i, _, s in select(gram, menu, 2)])


if __name__ == "__main__":
    main()
