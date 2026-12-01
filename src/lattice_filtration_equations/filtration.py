"""Exact canonical filtrations for orthogonal lattices and arbitrary rank two.

Input is an integer Gram matrix G for a basis of L. Vectors in Stage.basis
are integer coefficients in that original basis, not ambient coordinates.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import groupby
from math import gcd

Vector = tuple[int, ...]
Matrix = tuple[Vector, ...]


@dataclass(frozen=True)
class Stage:
    basis: tuple[Vector, ...]
    det_squared: int
    # Squared covolume of this stage's quotient by the preceding stage.
    quotient_det_squared: Fraction | None
    quotient_rank: int

    @property
    def rank(self) -> int:
        return len(self.basis)


def _gram(matrix) -> Matrix:
    g = tuple(tuple(row) for row in matrix)
    n = len(g)
    if n == 0 or any(len(row) != n for row in g):
        raise ValueError("Gram matrix must be nonempty and square")
    if any(type(x) is not int for row in g for x in row):
        raise ValueError("Gram matrix must have integer entries")
    if any(g[i][j] != g[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Gram matrix must be symmetric")
    return g


def _unit(n: int, i: int) -> Vector:
    return tuple(int(j == i) for j in range(n))


def _inner(g: Matrix, u: Vector, v: Vector) -> int:
    return sum(u[i] * g[i][j] * v[j] for i in range(len(g)) for j in range(len(g)))


def _gauss(g: Matrix) -> tuple[Vector, Vector]:
    """Unimodular rank-two Gauss reduction; first vector is shortest."""
    u, v = (1, 0), (0, 1)
    while True:
        a, c = _inner(g, u, u), _inner(g, v, v)
        if c < a:
            u, v = v, u
            continue
        b = _inner(g, u, v)
        if 2 * abs(b) <= a:
            return u, v
        q = (2 * b + a) // (2 * a)
        v = tuple(y - q * x for x, y in zip(u, v))


def canonical_filtration(matrix) -> tuple[Stage, ...]:
    """Compute 0=L0 < ... < Lk=L, with strictly increasing slopes.

    Supports diagonal positive integer Gram matrices of any rank and all
    positive definite integer Gram matrices of rank two. Raises NotImplementedError
    for other shapes; never presents a heuristic filtration as canonical.
    """
    g = _gram(matrix)
    n = len(g)
    if any(g[i][i] <= 0 for i in range(n)):
        raise ValueError("Gram matrix must be positive definite")
    result = [Stage((), 1, None, 0)]
    units = tuple(_unit(n, i) for i in range(n))
    if all(g[i][j] == 0 for i in range(n) for j in range(i)):
        basis = ()
        determinant = 1
        for length_sq, group in groupby(sorted(range(n), key=lambda i: g[i][i]),
                                        key=lambda i: g[i][i]):
            indices = tuple(group)
            qrank = len(indices)
            qdet = length_sq ** qrank
            basis += tuple(units[i] for i in indices)
            determinant *= qdet
            result.append(Stage(basis, determinant, Fraction(qdet), qrank))
        return tuple(result)
    if n != 2:
        raise NotImplementedError("Only diagonal Gram matrices and rank two are supported")
    det = g[0][0] * g[1][1] - g[0][1] ** 2
    if det <= 0:
        raise ValueError("Gram matrix must be positive definite")
    u, v = _gauss(g)
    a = _inner(g, u, u)
    if a * a < det:
        # Unique destabilizing primitive line; fix its sign for presentation.
        if next(x for x in u if x) < 0:
            u = tuple(-x for x in u)
        assert gcd(*u) == 1
        result.append(Stage((u,), a, Fraction(a), 1))
        result.append(Stage((u, v), det, Fraction(det, a), 1))
    else:
        # Equality is semistable, so no artificial intermediate stage.
        result.append(Stage(units, det, Fraction(det), 2))
    return tuple(result)
