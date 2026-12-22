"""CXXVII: exact orthogonal lattice quantization and normalized moments."""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_rational
from math import gcd, prod

from .cell_concentration import _orthogonal_diagonal
from .distance_moments import orthogonal_distance_moments
from .transformations import Lattice


@dataclass(frozen=True)
class NormalizedSecondMoment:
    """Unique positive nth root of a positive rational; degree need not be minimal."""

    radicand: F
    degree: int

    def __post_init__(self):
        object.__setattr__(self, "radicand", native_rational(self.radicand))
        if (type(self.radicand) not in (int, F) or self.radicand <= 0
                or type(self.degree) is not int or self.degree <= 0):
            raise ValueError("Expected a positive rational radicand and integer degree")
        object.__setattr__(self, "radicand", F(self.radicand))

    def compare(self, other):
        """Return -1, 0 or 1 using exact powers, not floating-point roots."""
        if type(other) is not NormalizedSecondMoment:
            if type(other) not in (int, F):
                raise ValueError("Expected a normalized moment or exact rational")
            other = native_rational(other)
            if other <= 0:
                return 1
            other = NormalizedSecondMoment(F(other), 1)
        g = gcd(self.degree, other.degree)
        left = self.radicand**(other.degree//g)
        right = other.radicand**(self.degree//g)
        return (left > right) - (left < right)


@dataclass(frozen=True)
class OrthogonalQuantization:
    """Uniform cell squared error and its dimensionless normalization."""

    rank: int
    mean_squared_error: F
    mean_squared_error_per_dimension: F
    squared_covolume: F
    normalized_second_moment: NormalizedSecondMoment

    def verify(self, lattice):
        """Replay the exact error, determinant and normalized positive root."""
        try:
            if (type(self.rank) is not int
                    or any(type(x) not in (int,F) for x in
                           (self.mean_squared_error,self.mean_squared_error_per_dimension,
                            self.squared_covolume))
                    or type(self.normalized_second_moment) is not NormalizedSecondMoment):
                return False
            return self==orthogonal_quantization(lattice)
        except (ValueError,TypeError,AttributeError,ArithmeticError):
            return False


def orthogonal_quantization(lattice):
    """Exact quantization moments for a supplied orthogonal rational Gram.

    The normalized moment is mean squared error per dimension divided by
    squared covolume to the power 1/rank, represented as a positive root.
    """
    g = _orthogonal_diagonal(lattice)
    n = len(g)
    mean = orthogonal_distance_moments(lattice).mean
    per_dimension = mean/n
    determinant = prod(g, start=F(1))
    normalized = NormalizedSecondMoment(per_dimension**n/determinant, n)
    return OrthogonalQuantization(n, mean, per_dimension, determinant, normalized)


def main():
    for g in ((1,), (1, 1), (1, 4), (1, 2), (1, 4, 9)):
        lattice = Lattice("orthogonal", tuple(
            tuple(x if i == j else 0 for j in range(len(g)))
            for i, x in enumerate(g)))
        q = orthogonal_quantization(lattice)
        m = q.normalized_second_moment
        print(f"Gram diagonal {g}: mean={q.mean_squared_error}, "
              f"normalized root={m.radicand}^(1/{m.degree}), "
              f"compare cube={m.compare(F(1, 12))}")


if __name__ == "__main__":
    main()
