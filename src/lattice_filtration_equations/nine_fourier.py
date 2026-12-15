"""CLXI. Direct F_9 determinant sums and comparison of two rings of size nine."""

from itertools import product

from sympy import Symbol, cyclotomic_poly, rem

from .gauss_domains import GaussStep, certified_domain
from .matrix_gauss import GaussScale, NinePlace, PrimePlace


# Independently tabulated powers of 1+i in F_3[i]. See lean/NineFourier.lean.
_ORBIT = ((1, 0), (1, 1), (0, 2), (1, 2), (2, 0), (2, 2), (0, 1), (2, 1))
_LOG = {x: j for j, x in enumerate(_ORBIT)}
_ZERO = (0, 0)
_FIELD = (_ZERO,) + _ORBIT


def _mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d) % 3, (a*d+b*c) % 3


def _trace(x):
    # x + x^3 in the base field.
    return (x[0] + _mul(_mul(x, x), x)[0]) % 3


def direct_nine_corner(place, t, *, first=(1, 0)):
    """Direct sum at frequency diag(first,1,...,1), over at most 9^4 matrices."""
    if type(place) is not NinePlace or type(t) is not int or not 0 <= t <= 2:
        raise ValueError("Expected a nine-element place and a rank in 0,1,2")
    if (type(first) is not tuple or len(first) != 2
            or any(type(c) is not int or not 0 <= c < 3 for c in first)
            or (t == 0 and first != (1, 0))):
        raise ValueError("Expected a canonical first entry, default only at rank zero")
    order = GaussScale((place,), t).order
    counts = [0]*order
    for entries in product(_FIELD, repeat=t*t):
        if t == 2:
            a, b, c, d = entries
            x, y = _mul(a, d), _mul(b, c)
            det = (x[0]-y[0]) % 3, (x[1]-y[1]) % 3
            scaled = _mul(first, a)
            tr = (scaled[0]+d[0]) % 3, (scaled[1]+d[1]) % 3
        elif t == 1:
            det = entries[0]
            tr = _mul(first, det)
        else:
            det, tr = (1, 0), _ZERO
        if det == _ZERO:
            continue
        j = _LOG[det]
        s = _trace(_mul(place.additive, tr))
        # Express the product as a 24th root first. Only order three
        # needs a sign to absorb a redundant factor of two.
        e = (3*j*place.power + 8*s) % 24
        sign = 1
        if order == 3 and e % 8:
            sign, e = -1, (e+12) % 24
        pos, remainder = divmod(e*order, 24)
        if remainder:
            raise ArithmeticError("Root outside the coefficient basis")
        counts[pos] += sign
    z = Symbol("z")
    phi = cyclotomic_poly(order, z)
    poly = rem(sum(n*z**j for j, n in enumerate(counts)), phi, z)
    return tuple(int(poly.coeff(z, j)) for j in range(phi.as_poly().degree()))


def frequency_classes(t, *, scalar=True):
    """Classes of nontrivial exponents from normalized generator responses.

    Compare the generator times the identity with the identity if scalar.
    Otherwise change only the first diagonal entry to the generator.
    """
    if type(t) is not int or t < 1 or type(scalar) is not bool:
        raise ValueError("Expected a positive rank and a Boolean scalar selector")
    groups = {}
    for k in range(1, 8):
        exponent = (-k * (t if scalar else 1)) % 8
        groups.setdefault(exponent, []).append(k)
    return tuple(tuple(group) for group in groups.values())


def main():
    for k in range(1, 8):
        v = NinePlace(k)
        scale = GaussScale((v,), 1)
        if direct_nine_corner(v, 2) != GaussScale((v,), 2).corner():
            raise ArithmeticError("Rank-two corner mismatch")
        profile = certified_domain((GaussStep(scale),)).profile
        print("Power, sum, Smith factors", k, scale.raw(), profile.smith)
    print("Scalar frequency classes at rank two", frequency_classes(2))
    print("One-entry classes at rank two", frequency_classes(2, scalar=False))
    prime = PrimePlace(3, 1)
    for t in (1, 2, 3):
        field = GaussScale((NinePlace(4),), t, 1)
        split = GaussScale((prime, prime), t, 1)
        print("Rank, exact agreement rank", t, field.operator().agreement(split.operator()).rank)


if __name__ == "__main__":
    main()
