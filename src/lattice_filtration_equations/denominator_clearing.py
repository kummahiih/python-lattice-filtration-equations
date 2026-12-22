"""CXIII: exact local correction witnesses and diagonal minimum losses.

Rational coordinate models over Z_(p), not the full complex IndexLe.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction

from .advanced_examples import matmul
from .dual_examples import determinant
from .rational_product_formula import product_formula
from .relative_lattice_height import relative_height, RelativeHeightCertificate


def _matrix(rows):
    a = tuple(tuple(row) for row in rows)
    if not a or len(a[0]) not in (1, 2) or any(len(row) != len(a[0]) for row in a):
        raise ValueError("Expected a nonempty matrix with one or two columns")
    if any(type(x) not in (int, F) for row in a for x in row):
        raise ValueError("Expected exact rational matrix entries")
    return tuple(tuple(native_fraction(x) for x in row) for row in a)


def _prime(p):
    if type(p) is not int or p < 2 or product_formula(p).valuations != ((p, 1),):
        raise ValueError("Expected a prime within the CX bound")
    return p


def _vp_positive(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def _diag(values):
    values = tuple(values)
    return tuple(tuple(F(x if i == j else 0) for j in range(len(values)))
                 for i, x in enumerate(values))


def _local_data(y, u, p):
    p = _prime(p)
    y, u = _matrix(y), _matrix(u)
    n = len(y[0])
    if len(u) != n or len(u[0]) != n:
        raise ValueError("Correction must be square with the family size")
    if any(x.denominator % p == 0 for row in u for x in row):
        raise ValueError("Correction entries must be p-integral")
    det = abs(determinant(u))
    if not det:
        raise ValueError("Correction must be nonsingular")
    corrected = matmul(y, u)
    if any(x.denominator % p == 0 for row in corrected for x in row):
        raise ValueError("Corrected columns are not p-integral")
    # The determinant of a p-integral matrix is p-integral.
    if det.denominator % p == 0:
        raise ArithmeticError("Determinant is not p-integral")
    loss = _vp_positive(det.numerator, p)
    return y, u, corrected, loss


@dataclass(frozen=True)
class LocalCorrectionCertificate:
    family: tuple
    correction: tuple
    prime: int
    corrected: tuple
    loss: int

    def verify(self):
        try:
            for matrix in (self.family, self.correction, self.corrected):
                if (type(matrix) is not tuple
                        or any(type(row) is not tuple for row in matrix)
                        or any(type(x) not in (int, F) for row in matrix for x in row)):
                    return False
            y, u, corrected, loss = _local_data(self.family, self.correction, self.prime)
            return (type(self.loss) is int and self.loss == loss
                    and self.family == y and self.correction == u
                    and self.corrected == corrected)
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def local_correction(family, correction, prime):
    """Check a supplied p-integral correction, without claiming minimality."""
    y, u, corrected, loss = _local_data(family, correction, prime)
    return LocalCorrectionCertificate(y, u, prime, corrected, loss)


@dataclass(frozen=True)
class DiagonalClearingCertificate:
    intersection: RelativeHeightCertificate

    @property
    def family(self):
        return _diag(self.intersection.scales)

    @property
    def global_correction(self):
        return self.intersection.right.matrix

    @property
    def coefficient_index(self):
        return self.intersection.indices[1]

    @property
    def prime_losses(self):
        return self.intersection.right_ledger.valuations

    def minimal_local(self, prime):
        """Construct an attaining correction for the diagonal row bound."""
        p = _prime(prime)
        powers = tuple(p ** _vp_positive(q.denominator, p)
                       for q in self.intersection.scales)
        return local_correction(self.family, _diag(powers), p)

    def verify(self):
        try:
            c = self.intersection
            if type(c) is not RelativeHeightCertificate or not c.verify():
                return False
            if any(x.denominator != 1 for row in matmul(self.family, self.global_correction)
                   for x in row):
                return False
            if abs(determinant(self.global_correction)) != self.coefficient_index:
                return False
            return all(self.minimal_local(p).loss == e for p, e in self.prime_losses)
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def diagonal_clearing(scales):
    """Exact minimal global and local corrections for nonzero diagonal scales."""
    c = DiagonalClearingCertificate(relative_height(scales))
    if not c.verify():
        raise ArithmeticError("Diagonal clearing certificate failed")
    return c


def main():
    c = diagonal_clearing((F(1, 2), F(1, 3)))
    print("global correction:", c.global_correction)
    print("coefficient index:", c.coefficient_index)
    print("prime losses:", c.prime_losses)
    for p in (2, 3, 5):
        w = c.minimal_local(p)
        print(f"p={p}: minimum loss {w.loss}, correction {w.correction}")
    w = local_correction(c.family, ((4, 0), (0, 1)), 2)
    print("valid nonminimal loss at 2:", w.loss)


if __name__ == "__main__":
    main()
