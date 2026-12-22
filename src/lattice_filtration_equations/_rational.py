"""Normalize rational components before exact arithmetic.

Fraction may retain the integer component types of its input Rational.
In particular, multiplying two otherwise valid Fraction values could wrap
if a component uses fixed-width arithmetic. Keep callers' existing domain
checks (including integer-only domains); this module is not a validator.
"""
from fractions import Fraction


def native_rational(value):
    """Normalize Fraction components, leaving other input types unchanged."""
    if type(value) is Fraction:
        n, d = value.numerator, value.denominator
        if type(n) is not int or type(d) is not int:
            return Fraction(int(n), int(d))
    return value


def native_fraction(value):
    """Like Fraction(value), with native Python integer components."""
    return native_rational(Fraction(value))
