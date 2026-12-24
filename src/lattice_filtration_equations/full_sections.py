"""CCXV. Full sections of a Euclidean lattice in integral coordinates.

Input vectors and returned bases are rows. Matrices of typed maps act on
columns. The two inputs specify subspaces, not chosen finite-index lattices.
"""
from dataclasses import dataclass
from fractions import Fraction

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from .advanced_examples import projected_gram, transpose
from .dual_examples import determinant, restricted_gram
from .saturated_agreement import integral_kernel
from .transformations import Lattice, LatticeMap, TransformationDiagram


@dataclass(frozen=True)
class Section:
    basis: tuple
    gram: tuple

    @property
    def rank(self):
        return len(self.basis)

    @property
    def det_squared(self):
        return determinant(self.gram)


def _inclusion(source, target, names):
    """Solve in the ambient chart, checking integrality before conversion."""
    matrix, _ = Matrix(target.basis).T.gauss_jordan_solve(Matrix(source.basis).T)
    if any(not x.is_Integer for x in matrix):
        raise ArithmeticError("Nonintegral inclusion")
    arrow = LatticeMap(Lattice(names[0], source.gram), Lattice(names[1], target.gram),
                       tuple(tuple(map(int, row)) for row in matrix.tolist()))
    if not arrow.is_isometric_embedding:
        raise ArithmeticError("Inclusion changed the induced metric")
    return arrow


@dataclass(frozen=True)
class SectionSum:
    left: Section
    right: Section
    meet: Section
    generated: Section
    join: Section
    inclusion: LatticeMap | None
    index: int
    contraction: Fraction

    @property
    def ratio(self):
        return (self.left.det_squared * self.right.det_squared
                / (self.meet.det_squared * self.join.det_squared))

    def diagram(self):
        """The two commuting squares with top M and J, and M → J."""
        if not self.meet.rank:
            raise ValueError("Typed lattice objects require a positive-rank meet")
        arrows = [self.inclusion]
        for label, side in (("A", self.left), ("B", self.right)):
            arrows.extend((_inclusion(self.meet, side, ("K", label)),
                           _inclusion(side, self.generated, (label, "M")),
                           _inclusion(side, self.join, (label, "J"))))
        return TransformationDiagram(arrows)


def _vectors(rows, n):
    rows = tuple(tuple(row) for row in rows)
    if any(len(row) != n or any(type(x) is not int for x in row) for row in rows):
        raise ValueError("Expected integer row vectors of ambient dimension")
    return rows


def _kernel(rows, n):
    return transpose(integral_kernel(rows, n).columns)


def _contraction(gram, left, right, meet):
    # A rational complement suffices for this ratio. The same change of
    # basis in the complement multiplies both determinants by the same square.
    if meet.rank == right.rank:
        return Fraction(1)
    rows = meet.basis + right.basis
    pivots = Matrix(rows).T.rref()[1]
    extra = tuple(rows[i] for i in pivots[meet.rank:])

    def residual(prefix):
        block = restricted_gram(gram, prefix.basis + extra)
        return determinant(projected_gram(block, prefix.rank))

    return residual(left) / residual(meet)


def section_sum(gram, left, right):
    """Compute full sections, their meet, integral sum and saturated join.

    Supply a positive definite integer or Fraction Gram matrix and two
    finite sequences of integer rows. Empty and redundant spans are valid.
    This exact calculation is intended for small inputs.
    """
    ambient = Lattice("L", gram)
    n = ambient.rank
    u, v = _vectors(left, n), _vectors(right, n)

    def measured(basis):
        return Section(basis, restricted_gram(ambient.gram, basis))

    # Coordinate annihilators use no metric. Their kernels are full sections.
    p, q = _kernel(u, n), _kernel(v, n)
    a, b = measured(_kernel(p, n)), measured(_kernel(q, n))
    meet = measured(_kernel(p + q, n))
    join = measured(_kernel(_kernel(u + v, n), n))

    # Removing a rationally redundant generator can lose integral points.
    # Column Hermite reduction preserves the entire generated subgroup.
    rows = a.basis + b.basis
    h = hermite_normal_form(Matrix(rows).T) if rows else Matrix.zeros(n, 0)
    generated = measured(tuple(tuple(map(int, col)) for col in h.T.tolist()))
    if generated.rank != join.rank or meet.rank + join.rank != a.rank + b.rank:
        raise ArithmeticError("Section ranks disagree")
    inclusion = _inclusion(generated, join, ("M", "J")) if join.rank else None
    index = int(abs(determinant(inclusion.matrix))) if inclusion else 1
    if index < 1 or generated.det_squared != index**2 * join.det_squared:
        raise ArithmeticError("Index and squared covolumes disagree")
    c = _contraction(ambient.gram, a, b, meet)
    if not (0 < c <= 1 and meet.det_squared * generated.det_squared
            == c * a.det_squared * b.det_squared):
        raise ArithmeticError("Projection and squared covolumes disagree")
    return SectionSum(a, b, meet, generated, join, inclusion, index, c)


def main():
    square = ((1, 0), (0, 1))
    cube = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    shared = (0, 0, 1)
    print("case | meet rank | index | D(sum) | D(join) | contraction | ratio")
    for label, gram, a, b in (
        ("axes", square, [(1, 0)], [(0, 1)]),
        ("diagonals", square, [(1, 1)], [(1, -1)]),
        ("oblique", square, [(1, 0)], [(1, 2)]),
        ("shared axis", cube, [shared, (1, 1, 0)], [shared, (1, -1, 0)]),
    ):
        s = section_sum(gram, a, b)
        print(label, s.meet.rank, s.index, s.generated.det_squared,
              s.join.det_squared, s.contraction, s.ratio, sep=" | ")


if __name__ == "__main__":
    main()
