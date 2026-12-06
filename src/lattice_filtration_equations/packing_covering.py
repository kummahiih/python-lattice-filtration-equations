"""CXXVI: exact packing and covering radii in orthogonal lattice charts."""

from dataclasses import dataclass
from fractions import Fraction as F

from .cell_concentration import _orthogonal_diagonal
from .transformations import Lattice


@dataclass(frozen=True)
class OrthogonalRadiusCertificate:
    """Squared radii and attaining witnesses in the supplied coefficient basis."""

    lattice: Lattice
    packing_squared: F
    covering_squared: F
    shortest_vector: tuple
    covering_target: tuple

    def verify(self):
        """Check the chart, universal bounds and attaining witnesses exactly.

        The diagonal norm separates: every nonzero integer vector has
        squared norm at least the minimum diagonal entry, and coordinate
        rounding puts every target within the sum of the quarter entries.
        A shortest vector and a centered cell corner attain these bounds.
        """
        try:
            g = _orthogonal_diagonal(self.lattice)
            n = len(g)
            if (type(self.packing_squared) not in (int, F)
                    or type(self.covering_squared) not in (int, F)
                    or type(self.shortest_vector) is not tuple
                    or type(self.covering_target) is not tuple
                    or len(self.shortest_vector) != n
                    or len(self.covering_target) != n
                    or any(type(z) is not int for z in self.shortest_vector)
                    or not any(self.shortest_vector)
                    or any(type(t) not in (int, F) or abs(t) != F(1, 2)
                           for t in self.covering_target)):
                return False
            shortest_norm = sum(w*z*z for w, z in zip(g, self.shortest_vector))
            corner_norm = sum(w*t*t for w, t in zip(g, self.covering_target))
            return (4*self.packing_squared == min(g) == shortest_norm
                    and self.covering_squared == sum(w/4 for w in g)
                    == corner_norm)
        except (ValueError, TypeError, AttributeError, IndexError):
            return False


def orthogonal_radii(lattice):
    """Certify squared packing and covering radii in an orthogonal basis.

    The radii refer to the real span of the lattice. No square roots,
    vertex enumeration, or search for an orthogonal basis are needed.
    """
    g = _orthogonal_diagonal(lattice)
    n = len(g)
    i = min(range(n), key=g.__getitem__)
    cert = OrthogonalRadiusCertificate(
        lattice, g[i]/4, sum(g, F(0))/4,
        tuple(int(j == i) for j in range(n)), (F(1, 2),)*n,
    )
    if not cert.verify():
        raise ArithmeticError("Orthogonal radius certificate failed")
    return cert


def main():
    for n in (1, 2, 10, 20):
        lattice = Lattice(f"Z^{n}", tuple(
            tuple(int(i == j) for j in range(n)) for i in range(n)))
        c = orthogonal_radii(lattice)
        print(f"rank {n}: packing squared={c.packing_squared}, "
              f"covering squared={c.covering_squared}, verified={c.verify()}")


if __name__ == "__main__":
    main()
