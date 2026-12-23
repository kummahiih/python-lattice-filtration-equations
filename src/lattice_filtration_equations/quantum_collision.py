"""CCIX. Exact positivity certificate for three supports sharing one error Gram.

All quantities are rational enclosures. The matching of moments follows
algebraically by trigonometric interpolation, independently of precision.
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil, factorial, floor

V = (25, 85, 125)
WORDS = ((3, 57, 105), (9, 45, 63, 105, 141), (9, 51, 69, 105, 141))


def _atan_bounds(q):
    # Alternating series for arctan(1/q), through powers 15 and 17.
    lo = sum(Fraction((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(8))
    return lo, lo + Fraction(1, 17*q**17)


def _pi_bounds():
    a, b = _atan_bounds(5)
    c, d = _atan_bounds(239)
    lo, hi = Fraction(31415926, 10**7), Fraction(31415927, 10**7)
    if not lo < 16*a - 4*d < 16*b - 4*c < hi:
        raise ArithmeticError("Machin bounds failed")
    return lo, hi


@lru_cache(maxsize=150)
def _sine(j):
    """Enclose sin(pi*j/150) for differences of sites on the register."""
    if abs(j) >= 150:
        raise ValueError("Not a site difference")
    if j < 0:
        lo, hi = _sine(-j)
        return -hi, -lo
    if not j:
        return Fraction(0), Fraction(0)
    a, b = _pi_bounds()
    ratio = Fraction(min(j, 150-j), 150)
    x, radius = ratio*a, ratio*(b-a)
    lower = sum((-1)**k * x**(2*k+1) / factorial(2*k+1) for k in range(6))
    upper = lower + x**13 / factorial(13)
    # Sine is 1-Lipschitz. Round outwards to keep products small.
    scale = 10**6
    return (Fraction(floor(scale*(lower-radius)), scale),
            Fraction(ceil(scale*(upper+radius)), scale))


def _product(factors):
    lo = hi = Fraction(1)
    for lower, upper in factors:
        corners = (lo*lower, lo*upper, hi*lower, hi*upper)
        lo, hi = min(corners), max(corners)
    return lo, hi


def _inverse(pair):
    lo, hi = pair
    if lo <= 0 <= hi:
        raise ArithmeticError("Interpolation denominator contains zero")
    return 1/hi, 1/lo


def _sum(intervals):
    pairs = list(intervals)
    return sum(a for a, _ in pairs), sum(b for _, b in pairs)


def _cardinal(x, t, target):
    return _product(_product((_sine(x-y), _inverse(_sine(t-y))))
                    for y in target if y != t)


def probability_bounds():
    """Return rigorous enclosures of the three U laws, in WORDS order."""
    source = WORDS[0]
    raw = {x: _inverse(_product(_sine(abs(x-y)) for y in source+V if y != x))
           for x in source}
    norm = _inverse(_sum(raw.values()))
    first = {x: _product((raw[x], norm)) for x in source}
    laws = [first]
    for target in WORDS[1:]:
        laws.append({t: _sum(_product((first[x], _cardinal(x, t, target)))
                              for x in source) for t in target})
    if any(lo <= 0 or hi >= 1 for law in laws for lo, hi in law.values()):
        raise ArithmeticError("Could not certify interior probabilities")
    return tuple(laws)


def main():
    for law in probability_bounds():
        print("U sites", tuple(law))
        print("Probability bounds in thousandths",
              [(floor(1000*lo), ceil(1000*hi)) for lo, hi in law.values()])


if __name__ == "__main__":
    main()
