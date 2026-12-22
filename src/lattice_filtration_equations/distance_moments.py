"""CXXIV: exact squared nearest-lattice-point distance moments and bounds."""

from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction

from .cell_concentration import _orthogonal_diagonal
from .transformations import Lattice


@dataclass(frozen=True)
class DistanceMoments:
    """Moments of squared distance for uniform orthogonal Voronoi-cell volume."""

    mean: F
    variance: F
    maximum: F


@dataclass(frozen=True)
class ShellProbabilityBounds:
    """Complementary bounds for the open squared-distance shell and its exterior."""

    inside_lower_bound: F
    outside_upper_bound: F


def orthogonal_distance_moments(lattice):
    """Exact mean, variance and maximum of squared nearest-point distance.

    The supplied basis must be orthogonal. The distribution is uniform
    continuous volume on its centered Voronoi cell, not a discrete Gaussian.
    """
    g = _orthogonal_diagonal(lattice)
    total = sum(g, F(0))
    return DistanceMoments(total/12, sum((x*x for x in g), F(0))/180,
                           total/4)


def orthogonal_distance_shell(lattice, half_width_squared):
    """Bound P(|D-E[D]| >= delta), where D is squared nearest-point distance.

    delta is a strictly positive integer or Fraction in squared-length
    units. The complementary inside event is |D-E[D]| < delta.
    Uses Chebyshev's inequality, clipped to one, and the known support.
    """
    if type(half_width_squared) not in (int, F) or half_width_squared <= 0:
        raise ValueError("Expected a positive exact squared-distance half-width")
    delta = native_fraction(half_width_squared)
    m = orthogonal_distance_moments(lattice)
    if delta > max(m.mean, m.maximum - m.mean):
        outside = F(0)
    else:
        outside = min(F(1), m.variance/(delta*delta))
    return ShellProbabilityBounds(1 - outside, outside)


def main():
    for n in (1, 2, 10, 20):
        lattice = Lattice(f"Z^{n}", tuple(
            tuple(int(i == j) for j in range(n)) for i in range(n)))
        m = orthogonal_distance_moments(lattice)
        b = orthogonal_distance_shell(lattice, m.mean/2)
        print(f"rank {n}: mean={m.mean}, variance={m.variance}, "
              f"outside bound at half-mean={b.outside_upper_bound}")


if __name__ == "__main__":
    main()
