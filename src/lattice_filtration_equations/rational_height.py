"""CXI: ordinary rational height, not the upstream family HeightLe."""
from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_fraction
from math import prod

from .rational_product_formula import ProductFormulaCertificate, product_formula


def multiplicative_height(value):
    """H(a/b) = max(|a|, b) for a reduced rational with b > 0.

    Includes zero (height 1). No factorization or floating logs required.
    """
    if type(value) not in (int, Fraction):
        raise ValueError("Expected an exact integer or Fraction")
    q = native_fraction(value)
    return max(abs(q.numerator), q.denominator)


@dataclass(frozen=True)
class RationalHeightCertificate:
    ledger: ProductFormulaCertificate
    height: int

    @property
    def real_factor(self):
        return max(Fraction(1), abs(self.ledger.value))

    @property
    def finite_factors(self):
        return tuple((p, max(Fraction(1), f))
                     for p, f in self.ledger.finite_factors)

    @property
    def denominator(self):
        return prod((f for _, f in self.finite_factors), start=Fraction(1))

    @property
    def local_product(self):
        return self.real_factor * self.denominator

    def verify(self):
        """Check the prime ledger, denominator and both height formulas."""
        if (type(self.ledger) is not ProductFormulaCertificate
                or type(self.height) is not int or not self.ledger.verify()):
            return False
        q = Fraction(self.ledger.value)
        return (self.denominator == q.denominator
                and self.height == multiplicative_height(q)
                and self.local_product == self.height)


def height_certificate(value):
    """Replay the local formula for a bounded nonzero rational, as in CX."""
    ledger = product_formula(value)
    certificate = RationalHeightCertificate(ledger, multiplicative_height(value))
    if not certificate.verify():
        raise ArithmeticError("Rational height certificate failed")
    return certificate


def main():
    for q in (Fraction(12, 35), Fraction(35, 12), Fraction(2, 3),
              Fraction(3, 2)):
        c = height_certificate(q)
        print(f"{q}: real factor {c.real_factor}, denominator {c.denominator}, height {c.height}")
    print("height after reciprocal cancellation:", multiplicative_height(1))


if __name__ == "__main__":
    main()
