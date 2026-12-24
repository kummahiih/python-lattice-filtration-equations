"""DSP II. From delay-stable integral lattices to flags and back to equations.

Matrices act on columns. The metric is ordinary sample energy. Smith form
selects a minimum number of scalar FIR output channels for a fixed horizon.
"""
from collections.abc import Sequence
from graphlib import CycleError, TopologicalSorter
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import groupby
from math import gcd

from sympy import Matrix, ZZ, zeros
from sympy.matrices.normalforms import (
    hermite_normal_form, smith_normal_decomp, smith_normal_form,
)

from .filter_equations import Circuit, Scalar, exact, fir_bank
from .filtration import Stage


def _integer(matrix):
    return all(x.is_Integer for x in matrix)


def _rows(matrix):
    return tuple(tuple(map(int, row)) for row in matrix.tolist())


@dataclass(frozen=True)
class DelayLattice:
    """Full integer column basis B, requiring B^{-1} D B integral.

    Return Stage coefficients in the supplied basis, even after changing
    to a lower triangular chart. No orthogonality of B is assumed.
    """
    basis: tuple[tuple[int, ...], ...]
    shift: tuple[tuple[int, ...], ...] = field(init=False)
    pivots: tuple[int, ...] = field(init=False)
    stages: tuple[Stage, ...] = field(init=False)

    def __post_init__(self):
        rows = tuple(tuple(row) for row in self.basis)
        n = len(rows)
        if (not n or any(len(row) != n or any(type(x) is not int for x in row)
                         for row in rows)):
            raise ValueError("expected a nonempty square integer basis")
        b = Matrix(rows)
        if not b.det():
            raise ValueError("basis must have full rank")
        inv = b.inv()
        d = zeros(n)
        for j in range(1, n):
            d[j, j-1] = 1
        shift = inv*d*b
        if not _integer(shift):
            raise ValueError("not closed under unit delay")
        lower = hermite_normal_form(b[::-1, :])[::-1, ::-1]
        change = inv*lower
        pivots = tuple(map(int, lower.diagonal()))
        if (not lower.is_lower or not _integer(change) or abs(change.det()) != 1
                or min(pivots) <= 0 or any(a % b for a, b in zip(pivots, pivots[1:]))):
            raise ArithmeticError("invalid triangular chart")
        columns = _rows(change.T[::-1, :])
        stages = [Stage((), 1, None, 0)]
        for pivot, block in groupby(reversed(pivots)):
            rank = len(tuple(block))
            squared = pivot**(2*rank)
            prev = stages[-1]
            stages.append(Stage(columns[:prev.rank+rank], prev.det_squared*squared,
                                Fraction(squared), rank))
        object.__setattr__(self, "basis", rows)
        object.__setattr__(self, "shift", _rows(shift))
        object.__setattr__(self, "pivots", pivots)
        object.__setattr__(self, "stages", tuple(stages))

    @property
    def invariant_factors(self) -> tuple[int, ...]:
        """Nontrivial factors of the input quotient, distinct from pivots."""
        diagonal = smith_normal_form(Matrix(self.basis), domain=ZZ).diagonal()
        return tuple(abs(int(t)) for t in diagonal if abs(t) > 1)

    def minimal_taps(self) -> tuple[tuple[Fraction, ...], ...]:
        """Lift generators of the character group modulo adjoint delay."""
        b = Matrix(self.basis)
        relations = b.T.row_join(Matrix(self.shift).T)
        smith, u, v = smith_normal_decomp(relations, domain=ZZ)
        if (smith != u*relations*v or abs(u.det()) != 1 or abs(v.det()) != 1
                or smith != smith_normal_form(relations, domain=ZZ)):
            raise ArithmeticError("invalid Smith decomposition")
        lifts = u.inv().T*b.inv()
        # A final-tick functional reads taps in reverse order.
        return tuple(tuple(Fraction(int(x.p), int(x.q)) % 1 for x in reversed(row))
                     for row, t in zip(lifts.tolist(), smith.diagonal()) if abs(t) > 1)

    def synthesize(self) -> Circuit | None:
        """None denotes the empty family of constraints for the whole grid."""
        taps = self.minimal_taps()
        return fir_bank(taps) if taps else None


def cascade_indices(a: Scalar, b: Scalar, n: int) -> tuple[int, int, int]:
    """Indices for state histories ab, ba and their common output history."""
    a, b = exact(a), exact(b)
    if not 0 < a < 1 or not 0 < b < 1 or type(n) is not int or n < 1:
        raise ValueError("expected two RC poles and a positive horizon")
    q, s = a.denominator, b.denominator
    left = gcd(q-a.numerator, s**n)
    right = gcd(s-b.numerator, q**n)
    size = (q*s)**n
    return size//left, size//right, size//(left*right)


def uniform_order(poles: Sequence[Scalar]) -> tuple[int, ...] | None:
    """Order the given section indices to lose no integer words at any horizon.

    None means the precedence constraints cycle. This leaves fixed-horizon
    feasibility open. Original indices distinguish repeated coefficients.
    """
    values = tuple(map(exact, poles))
    if not values or any(not 0 < a < 1 for a in values):
        raise ValueError("expected a nonempty list of RC poles")
    graph = TopologicalSorter()
    for i, a in enumerate(values):
        graph.add(i, *(j for j, b in enumerate(values)
                       if gcd(a.denominator, b.denominator-b.numerator) > 1))
    try:
        return tuple(graph.static_order())
    except CycleError:
        return None


def main() -> None:
    from . import filtration_equations
    from .filter_equations import cascade
    half, third = Fraction(1, 2), Fraction(1, 3)
    for a, b in ((half, third), (third, half), (half, half)):
        domain = cascade(a, b).observe(2, ("u", "v")).integral_source()
        lattice = DelayLattice(domain.level.kernel)
        print((a, b), lattice.pivots, lattice.invariant_factors,
              filtration_equations(lattice.stages).chain, lattice.minimal_taps())


if __name__ == "__main__":
    main()
