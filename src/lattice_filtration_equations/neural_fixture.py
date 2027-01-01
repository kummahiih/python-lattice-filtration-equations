"""CCXXVIII. Two Walsh blocks indistinguishable by single-channel scores."""
from fractions import Fraction

from sympy import Matrix, Rational, diag, ones


def walsh_layer(k=3):
    """Return exact weight and input second-moment matrices for rational k > 1.

    Both blocks have unit precision diagonal and the same Gram diagonal.
    Deleting the first eight channels costs k times as much as deleting
    the last eight, the unique optimum at that budget.
    """
    if type(k) is Fraction:
        k = Rational(int(k.numerator), int(k.denominator))
    elif type(k) is int:
        k = Rational(k)
    if not isinstance(k, Rational) or k <= 1:
        raise ValueError("Expected a rational condition number greater than one")

    m = 2 / (k + 1)
    M = k * m
    a = (1 + M) / 2
    e = (4 - a) / 3
    z = (a + 2) / (2 * a + 1)
    x = a * z

    # The first character is constant. The columns have squared length 8.
    walsh = Matrix([[(-1) ** (i & j).bit_count() for j in range(8)] for i in range(8)])

    def gram(*spectrum):
        return walsh * diag(*(Rational(1) / v for v in spectrum)) * walsh.T / 8

    bad = gram(m, M, a, 1, 1, e, e, e)
    good = gram(M, m, x, x, z, e, e, e)
    return ones(1, 16), diag(bad, good)
