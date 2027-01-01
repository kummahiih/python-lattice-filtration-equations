"""Universal persistence of canonical spans under a bounded change of lattice.

The supplied canonical filtration is a premise. Only ranks and squared
covolumes enter the arithmetic, independently of any discovery algorithm.
"""
from dataclasses import dataclass, field
from fractions import Fraction

from sympy import integer_nthroot

from ._rational import native_fraction


def _positive_integer(value):
    if type(value) is not int or value < 1:
        raise ValueError("Ranks of quotients and moduli must be positive integers")
    return value


def _squared_covolume(value):
    if type(value) not in (int, Fraction):
        raise ValueError("Expected an integer or Fraction squared covolume")
    value = native_fraction(value)
    if value <= 0:
        raise ValueError("Squared covolumes must be positive")
    return value


@dataclass(frozen=True)
class PersistenceBoundary:
    """Exact comparison for the old span of cumulative rank `rank`."""

    rank: int
    left_rank: int
    left_det_squared: Fraction
    right_rank: int
    right_det_squared: Fraction
    modulus: int
    ratio: Fraction = field(init=False, repr=False)

    def __post_init__(self):
        _positive_integer(self.modulus)
        r, s = _positive_integer(self.left_rank), _positive_integer(self.right_rank)
        if type(self.rank) is not int or self.rank < r:
            raise ValueError("Invalid cumulative rank at boundary")
        a = _squared_covolume(self.left_det_squared)
        b = _squared_covolume(self.right_det_squared)
        ratio = b**r / a**s
        if ratio <= 1:
            raise ValueError("Canonical quotient slopes must strictly increase")
        object.__setattr__(self, "left_det_squared", a)
        object.__setattr__(self, "right_det_squared", b)
        object.__setattr__(self, "ratio", ratio)

    @property
    def power(self) -> int:
        return 2 * self.left_rank * self.right_rank

    @property
    def guaranteed(self) -> bool:
        return self.modulus**self.power < self.ratio

    @property
    def at_equality(self) -> bool:
        """A tie already permits loss of this span."""
        return self.modulus**self.power == self.ratio

    @property
    def max_guaranteed_modulus(self) -> int:
        """Largest m with m**power * denominator strictly below numerator."""
        ratio = self.ratio
        bound = (ratio.numerator - 1) // ratio.denominator
        return int(integer_nthroot(bound, self.power)[0])


@dataclass(frozen=True)
class StagePersistence:
    """Universal test on mM ⊆ N ⊆ M, conditional on the supplied grades.

    Guarantees concern N intersected with each old span. New stages can
    appear. A vulnerable rank means some N loses the span, with no decision
    about any particular N.
    """

    modulus: int
    quotients: tuple[tuple[int, Fraction], ...]
    boundaries: tuple[PersistenceBoundary, ...] = field(init=False)

    def __post_init__(self):
        _positive_integer(self.modulus)
        grades = tuple((_positive_integer(r), _squared_covolume(a))
                       for r, a in self.quotients)
        cuts = []
        rank = 0
        for (r, a), (s, b) in zip(grades, grades[1:]):
            rank += r
            cuts.append(PersistenceBoundary(rank, r, a, s, b, self.modulus))
        object.__setattr__(self, "quotients", grades)
        object.__setattr__(self, "boundaries", tuple(cuts))

    @classmethod
    def from_quotients(cls, quotients, *, modulus: int) -> "StagePersistence":
        """Use already certified (rank, squared covolume) pairs in slope order."""
        return cls(modulus, tuple(quotients))

    @property
    def rank(self) -> int:
        return sum(r for r, _ in self.quotients)

    @property
    def guaranteed_ranks(self) -> tuple[int, ...]:
        return tuple(c.rank for c in self.boundaries if c.guaranteed)

    @property
    def vulnerable_ranks(self) -> tuple[int, ...]:
        return tuple(c.rank for c in self.boundaries if not c.guaranteed)

    @property
    def all_stages_preserved(self) -> bool:
        return all(c.guaranteed for c in self.boundaries)

    @property
    def max_guaranteed_modulus(self) -> int | None:
        """Largest modulus preserving every old span, or None if unbounded."""
        return min((c.max_guaranteed_modulus for c in self.boundaries), default=None)

    @property
    def block_ranks(self) -> tuple[int, ...]:
        """Dimensions of consecutive sections between guaranteed cuts."""
        if not self.quotients:
            return ()
        ranks = (0, *self.guaranteed_ranks, self.rank)
        return tuple(b - a for a, b in zip(ranks, ranks[1:]))

    def verify(self, stages, *, modulus: int) -> bool:
        """Check the profile, modulus and both sides of each integer threshold."""
        try:
            if self != stage_persistence(stages, modulus=modulus):
                return False
            for cut in self.boundaries:
                a = cut.left_det_squared ** cut.right_rank
                b = cut.right_det_squared ** cut.left_rank
                t = cut.max_guaranteed_modulus
                if not (a * t**cut.power < b <= a * (t + 1)**cut.power
                        and cut.guaranteed == (modulus <= t)):
                    return False
            return True
        except (AttributeError, TypeError, ValueError, ArithmeticError):
            return False


def stage_persistence(stages, *, modulus: int) -> StagePersistence:
    """Certify which old spans persist throughout the complete modulus interval.

    Supply the whole canonical filtration, including its zero stage, as
    returned by canonical_filtration or canonical_small_filtration(...).stages.
    The rank increments, determinant ratios and strict slope order are checked.
    Basis geometry, saturation and semistability must be certified separately.
    """
    stages = iter(stages)
    first = next(stages, None)
    if (first is None or type(first.rank) is not int or first.rank != 0
            or type(first.quotient_rank) is not int or first.quotient_rank != 0
            or first.quotient_det_squared is not None
            or _squared_covolume(first.det_squared) != 1):
        raise ValueError("Expected the zero stage with squared covolume one")
    rank, det = 0, Fraction(1)
    grades = []
    for stage in stages:
        r = _positive_integer(stage.quotient_rank)
        a = _squared_covolume(stage.quotient_det_squared)
        rank += r
        det *= a
        if type(stage.rank) is not int or stage.rank != rank:
            raise ValueError("Inconsistent cumulative rank")
        if _squared_covolume(stage.det_squared) != det:
            raise ValueError("Inconsistent cumulative squared covolume")
        grades.append((r, a))
    return StagePersistence.from_quotients(grades, modulus=modulus)
