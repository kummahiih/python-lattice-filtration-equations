"""CXIV: exact small Gram determinant bounds and correction identities."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import prod

from .advanced_examples import matmul, transpose
from .dual_examples import determinant, restricted_gram
from .exterior_geometry import ExteriorPower
from .transformations import Lattice, exact_matrix


def _exact_rows(rows):
    return (type(rows) is tuple and all(type(row) is tuple
            and all(type(x) in (int, F) for x in row) for row in rows))


def _family(lattice, columns):
    if not isinstance(lattice, Lattice) or not 1 <= lattice.rank <= 3:
        raise ValueError("Expected an ambient lattice of rank one to three")
    y = tuple(tuple(row) for row in columns)
    if len(y) != lattice.rank or not 1 <= len(y[0]) <= lattice.rank:
        raise ValueError("Expected one to ambient-rank columns")
    return exact_matrix(y, lattice.rank, len(y[0]))


def _bounds(lattice, y):
    y = _family(lattice, y)
    rows = transpose(y)
    gram = restricted_gram(lattice.gram, rows)
    d = determinant(gram)
    bound = prod(gram[i][i] for i in range(len(gram)))
    exterior = ExteriorPower(lattice, len(rows))
    wedge = exterior.wedge(rows)
    if exterior.norm_squared(wedge) != d or not 0 <= d <= bound:
        raise ArithmeticError("Gram determinant bound or exterior check failed")
    return y, gram, d, bound


@dataclass(frozen=True)
class GramBoundCertificate:
    lattice: Lattice
    family: tuple
    gram: tuple
    volume_squared: F
    hadamard_bound: F

    @property
    def independent(self):
        return self.volume_squared > 0

    def verify(self):
        try:
            if (not _exact_rows(self.family) or not _exact_rows(self.gram)
                    or type(self.volume_squared) not in (int,F)
                    or type(self.hadamard_bound) not in (int,F)):
                return False
            return (self.family, self.gram, self.volume_squared,
                    self.hadamard_bound) == _bounds(self.lattice, self.family)
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def gram_bound(lattice, columns):
    """Exact Hadamard bound, allowing dependent and zero columns."""
    return GramBoundCertificate(lattice, *_bounds(lattice, columns))


@dataclass(frozen=True)
class GramCorrectionCertificate:
    before: GramBoundCertificate
    correction: tuple
    after: GramBoundCertificate
    determinant_squared: F

    def verify(self):
        try:
            if (type(self.before) is not GramBoundCertificate
                    or type(self.after) is not GramBoundCertificate
                    or not _exact_rows(self.correction)
                    or type(self.determinant_squared) not in (int,F)
                    or not self.before.verify() or not self.after.verify()):
                return False
            if not self.before.independent:
                return False
            y = self.before.family
            k = len(y[0])
            u = exact_matrix(self.correction, k, k)
            d = determinant(u)**2
            return (d > 0 and self.determinant_squared == d
                    and self.after.lattice == self.before.lattice
                    and self.after.family == matmul(y, u)
                    and self.after.gram == matmul(transpose(u), matmul(self.before.gram, u))
                    and self.after.volume_squared == d*self.before.volume_squared)
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def gram_correction(lattice, columns, correction):
    """Check a square nonsingular rational correction of independent columns."""
    before = gram_bound(lattice, columns)
    if not before.independent:
        raise ValueError("Correction requires independent columns")
    k = len(before.family[0])
    u = exact_matrix(correction, k, k)
    d = determinant(u)**2
    if not d:
        raise ValueError("Correction must be nonsingular")
    after = gram_bound(lattice, matmul(before.family, u))
    certificate = GramCorrectionCertificate(before, u, after, d)
    if not certificate.verify():
        raise ArithmeticError("Gram correction identity failed")
    return certificate


def main():
    lattice = Lattice("plane", ((1, 0), (0, 1)))
    for label, y in (("square", ((1, 0), (0, 1))),
                     ("rectangle", ((2, 0), (0, 3))),
                     ("tilted", ((1, 1), (0, 2))),
                     ("dependent", ((1, 2), (0, 0)))):
        c = gram_bound(lattice, y)
        print(f"{label}: volume squared {c.volume_squared}, bound {c.hadamard_bound}")
    c = gram_correction(lattice, ((F(1, 2), 0), (0, F(1, 3))),
                        ((2, 0), (0, 3)))
    print("correction:", c.before.volume_squared, c.determinant_squared,
          c.after.volume_squared)


if __name__ == "__main__":
    main()
