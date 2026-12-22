"""CX: exact rational prime valuations and the product formula.

Bounded teaching implementation; no general number-field heights or
factorization performance claim.
"""
from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_fraction
from math import prod

# Limit reduced components, not the spelling of an input fraction.
MAX_COMPONENT = 10**8


def _rational(value):
    if type(value) not in (int, Fraction):
        raise ValueError("Expected an exact integer or Fraction")
    q = native_fraction(value)
    if not q:
        raise ValueError("Product formula requires a nonzero rational")
    if max(abs(q.numerator), q.denominator) > MAX_COMPONENT:
        raise ValueError("Reduced numerator or denominator exceeds toy bound")
    return q


def _factor(n):
    """Factor a positive bounded integer by exact trial division."""
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


@dataclass(frozen=True)
class ProductFormulaCertificate:
    value: Fraction
    valuations: tuple[tuple[int, int], ...]

    @property
    def real_factor(self):
        return abs(self.value)

    @property
    def finite_factors(self):
        return tuple((p, Fraction(p) ** (-e)) for p, e in self.valuations)

    @property
    def finite_product(self):
        return prod((factor for _, factor in self.finite_factors), start=Fraction(1))

    @property
    def total(self):
        return self.real_factor * self.finite_product

    def verify(self):
        """Check prime labels, canonical support and exact reconstruction."""
        try:
            q = _rational(self.value)
        except ValueError:
            return False
        if type(self.valuations) is not tuple:
            return False
        numerator = denominator = 1
        previous = 1
        for pair in self.valuations:
            if type(pair) is not tuple or len(pair) != 2:
                return False
            p, e = pair
            if (type(p) is not int or type(e) is not int
                    or not previous < p <= MAX_COMPONENT
                    or not 0 < abs(e) <= MAX_COMPONENT.bit_length()
                    or _factor(p) != {p: 1}):
                return False
            if e > 0:
                numerator *= p ** e
            else:
                denominator *= p ** (-e)
            if numerator > abs(q.numerator) or denominator > q.denominator:
                return False
            previous = p
        return (numerator == abs(q.numerator) and denominator == q.denominator
                and self.total == 1)


def product_formula(value):
    """Return a checked certificate for a nonzero bounded rational."""
    q = _rational(value)
    numerator, denominator = _factor(abs(q.numerator)), _factor(q.denominator)
    valuations = tuple((p, numerator.get(p, 0) - denominator.get(p, 0))
                       for p in sorted(numerator.keys() | denominator.keys()))
    certificate = ProductFormulaCertificate(q, valuations)
    if not certificate.verify():
        raise ArithmeticError("Rational product formula certificate failed")
    return certificate


def main():
    q = product_formula(Fraction(12, 35))
    print("rational:", q.value)
    for (p, exponent), (_, factor) in zip(q.valuations, q.finite_factors):
        print(f"p={p}: valuation={exponent}, local factor={factor}")
    print("real factor:", q.real_factor)
    print("finite product:", q.finite_product)
    print("all places:", q.total)


if __name__ == "__main__":
    main()
