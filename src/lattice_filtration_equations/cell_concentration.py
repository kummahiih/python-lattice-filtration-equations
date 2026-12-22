"""CXXIII: exact fractional boundary layers of orthogonal Voronoi cells."""

from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction

from .transformations import Lattice


@dataclass(frozen=True)
class CellConcentration:
    """Fractions of continuous cell volume, not lattice point counts."""

    central_fraction: F
    boundary_fraction: F


def _orthogonal_diagonal(lattice):
    """Validate a typed positive-rank orthogonal basis and return its diagonal."""
    if type(lattice) is not Lattice:
        raise ValueError("Expected a typed Lattice")
    n = lattice.rank
    if n == 0 or any(lattice.gram[i][j] != 0
                     for i in range(n) for j in range(i)):
        raise ValueError("Expected a positive-rank orthogonal basis")
    return tuple(lattice.gram[i][i] for i in range(n))


def orthogonal_cell_concentration(lattice, inset):
    """Common fractional inset on each side of every orthogonal basis axis.

    The supplied basis must be orthogonal. The inset is an exact integer
    or Fraction in [0, 1/2], measured relative to each full axis length.
    The boundary layer is the complement of the retained central box
    (boundary conventions do not change its volume).
    """
    n = len(_orthogonal_diagonal(lattice))
    if type(inset) not in (int, F):
        raise ValueError("Expected an exact integer or Fraction inset")
    t = native_fraction(inset)
    if not 0 <= t <= F(1, 2):
        raise ValueError("Expected an inset between zero and one half")
    central = (1 - 2*t)**n
    return CellConcentration(central, 1 - central)


def main():
    for n in (1, 2, 10, 20):
        lattice = Lattice(f"Z^{n}", tuple(
            tuple(int(i == j) for j in range(n)) for i in range(n)))
        result = orthogonal_cell_concentration(lattice, F(1, 20))
        print(f"rank {n}: central={result.central_fraction}, "
              f"boundary={result.boundary_fraction}")


if __name__ == "__main__":
    main()
