"""Enclose the full fractional-part autocorrelation at rational dilations.

Run with Python 3.10+ and its standard library. All intervals are rational.
This evaluates the defining integral independently of the crossing formula,
the BBLS expansion and the value of Euler's constant. It checks finite data
and does not prove a limiting coefficient or a remainder estimate for A.
"""

from fractions import Fraction as F
from functools import lru_cache


SCALE = 10**30
MOMENTS = 40


def _log_ratio(a, b):
    """Enclose log(a/b) for 1 <= a/b <= 2 by the odd-power series."""
    if not 0 < b <= a <= 2*b:
        raise ValueError("ratio must belong to [1,2]")
    # z = (a-b)/(a+b) <= 1/3. Round each positive summand down.
    x, y = a-b, a+b
    num, den = x, y
    total = 0
    for j in range(32):
        total += (2*SCALE*num) // ((2*j+1)*den)
        num *= x*x
        den *= y*y
    # The remainder is at most 2*(1/3)^65 / (65*(1-1/9)) < 1/SCALE.
    return F(total, SCALE), F(total+33, SCALE)


@lru_cache(maxsize=MOMENTS)
def _odd_sum(s):
    """Enclose sum (2*k+1)^(-s) for k >= 1, using a finite prefix."""
    n = 2**18 if s <= 3 else 2**13
    total = sum(SCALE // (2*k+1)**s for k in range(1, n))
    lo, hi = F(total, SCALE), F(total+n-1, SCALE)
    if s == 2:
        # 1/(2k+1)^2 = (1-1/(2k+1)^2)/(4k(k+1)). Telescope the latter weight.
        tail = F(1, 4*n)
        return lo + tail*(1-F(1, (2*n+1)**2)), hi + tail
    # Integral from n to infinity, plus at most the first omitted term.
    tail = F(1, 2*(s-1)*(2*n+1)**(s-1))
    return lo + tail, hi + tail + F(1, (2*n+1)**s)


def _cells(p, q):
    """Joint breakpoints in x=p*q*u and the two floors on each interval."""
    cut = sorted(set(range(0, p*q+1, p)) | set(range(0, p*q+1, q)))
    return [(a, b, a//p, a//q) for a, b in zip(cut, cut[1:])]


def _first_period(p, q, cells):
    """Integrate h(u)/u^2 for 0 < u < 1, with h={q*u}{p*u}."""
    # On a cell h/u^2 = pq - (pi+qj)/u + ij/u^2.
    lo = hi = F(p*q)
    for a, b, i, j in cells:
        if not a:
            continue  # Both floors vanish. The constant term is already included.
        lower, upper = _log_ratio(b, a)
        # Round before summing to avoid large common denominators.
        term = (SCALE*i*j*p*q*(b-a)) // (a*b)
        lo += F(term, SCALE) - (p*i+q*j)*upper
        hi += F(term+1, SCALE) - (p*i+q*j)*lower
    return lo, hi


def _moment(p, q, cells, r):
    """Exact integral of h(u)*(2*u-1)^r on [0,1]."""
    # Put L=pq and t=L(2u-1). Then h=(t+L-2pi)(t+L-2qj)/(4L).
    # All endpoints in t are integers. Divide only after summing each power.
    length = p*q
    linear = constant = 0
    for a, b, i, j in cells:
        x, y = 2*a-length, 2*b-length
        alpha, beta = length-2*p*i, length-2*q*j
        left, right = x**(r+1), y**(r+1)
        constant += alpha*beta*(right-left)
        linear += (alpha+beta)*(y*right-x*left)
    quadratic = 0 if r%2 else 2*length**(r+3)
    return (F(constant, r+1) + F(linear, r+2) + F(quadratic, r+3)) / (8*length**(r+2))


def autocorrelation(p, q):
    """Return rigorous lower and upper bounds on A(p/q) for positive integers."""
    if any(type(n) is not int or n < 1 for n in (p, q)):
        raise ValueError("positive integers required")
    # Write y=q(k+u). For k>=1 expand 4/(2k+1+(2u-1))^2.
    # The absolute ratio is at most 1/3. Include odd moments since h need not be symmetric.
    cells = _cells(p, q)
    lo, hi = _first_period(p, q, cells)
    for r in range(MOMENTS):
        moment = _moment(p, q, cells, r)
        if abs(moment) > F(1, r+1):
            raise ArithmeticError("moment outside its elementary bounds")
        lower, upper = _odd_sum(r+2)
        factor = (-1)**r*4*(r+1)*moment
        if factor < 0:
            lower, upper = upper, lower
        lo += factor*lower
        hi += factor*upper
    # S_s <= 3^(-s)*(1+3/(2*(s-1))) <= (5/2)*3^(-s) by integral comparison.
    # In absolute value the omitted terms sum to at most sum_{r>=M} 10/3^(r+2).
    tail = F(5, 3**(MOMENTS+1))
    return (lo-tail)/q, (hi+tail)/q


def coefficient(n):
    """Enclose C(d) = (A(1+d)-(1+d)A(1)-d*log(d)/2+d/2)/d^2, d=1/n."""
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    lo, hi = autocorrelation(n+1, n)
    base_lo, base_hi = autocorrelation(1, 1)
    k = n.bit_length()-1
    a, b = _log_ratio(2, 1)
    c, e = _log_ratio(n, 2**k)
    return (n*n*lo - n*(n+1)*base_hi + n*(1+k*a+c)/2,
            n*n*hi - n*(n+1)*base_lo + n*(1+k*b+e)/2)


def main():
    # Outward-rounded targets for a regression check, never inputs to integration.
    for n, lower in ((10, -706172), (100, -745331), (1000, -749530)):
        lo, hi = coefficient(n)
        if not F(lower, 10**6) < lo <= hi < F(lower+1, 10**6):
            raise ArithmeticError(f"coefficient check failed at n={n}")
        left = -(lo*10**6 // 1)
        right = (-hi*10**6) // 1
        print(f"-0.{left:06d} < C(1/{n}) < -0.{right:06d}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
