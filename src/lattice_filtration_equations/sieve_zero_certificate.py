"""Certify a disk containing exactly one simple zeta zero on the critical line.

CXCII. Run this file with Python 3.10+ and no dependencies. See
doc/sieve-zero-proofs.md for the analytic proof. All bounds use integers
and fractions. Let T be the sum over j >= 0 of max(1 - |x - (4j+2)|, 0).

    M(s) = integral from 1 to infinity of T(x) x^(-s-2) dx.

Each tent gives a second difference, so s(s+1) M(s) equals
(1-2^(1-s))(1-2^(-s)) zeta(s) by continuation. In the open critical strip
the zeros agree with multiplicity. The bounds below make the map
s -> s - M(s)/M'(c) a contraction. Reflection s -> 1-conjugate(s)
preserves the disk, so uniqueness puts its zero on the critical line.
The numerical certificate does not count zeros outside this disk.
"""

from fractions import Fraction as F
from math import factorial


J = 100
RADIUS = F(1, 100)
REAL, IMAG, DEN = 100, 2827, 200  # c = (100 + 2827 i)/200
SCALE = 10**14
TERMS = 16
DEGREE = 280


def _check(condition: bool, message: str) -> None:
    if not condition:
        raise ArithmeticError(message)


def _log_series(y: F) -> F:
    """First TERMS terms of log((1+y)/(1-y)) for 0 <= y <= 1/3."""
    _check(0 <= y <= F(1, 3), "logarithm outside reduction interval")
    return 2 * sum(y**k / k for k in range(1, 2 * TERMS, 2))


def _scaled_log(n: int, log_two: F) -> int:
    """Lower approximation to log(n) in units of 1/SCALE."""
    e = n.bit_length() - 1
    _check(0 <= e <= 8, "logarithm outside dyadic range")
    a = 1 << e
    value = e * log_two + _log_series(F(n - a, n + a))
    return (SCALE * value) // 1


def _scaled_power(log_n: int) -> tuple[int, int]:
    """Round both coordinates of the exact exponential polynomial down."""
    # z = -c * log_n/SCALE = (x + i y)/d.
    x, y, d = -REAL * log_n, -IMAG * log_n, DEN * SCALE
    # Start with P = 1 and replace P by 1 + z P/k in descending order.
    # Represent P by (a + i b)/q so cancellation costs no precision.
    a, b, q = 1, 0, 1
    for k in range(DEGREE, 0, -1):
        q *= d * k
        a, b = q + x * a - y * b, x * b + y * a
    return (SCALE * a) // q, (SCALE * b) // q


def _partial_sums() -> tuple[F, F]:
    """Return squared moduli of approximations to H_J(c) and H'_J(c)."""
    log_two = _log_series(F(1, 3))
    u = v = du = dv = 0
    for j in range(J):
        for offset, weight in ((1, 1), (2, -2), (3, 1)):
            n = 4 * j + offset
            ell = _scaled_log(n, log_two)
            _check(0 <= ell and ell + 2 < 6 * SCALE, "need log(n) < 6")
            a, b = _scaled_power(ell)
            u += weight * a
            v += weight * b
            du -= weight * ell * a
            dv -= weight * ell * b
    return F(u*u + v*v, SCALE**2), F(du*du + dv*dv, SCALE**4)


def certify() -> dict[str, F]:
    """Verify all rational inequalities, raising ArithmeticError on failure."""
    sigma, t, r = F(REAL, DEN), F(IMAG, DEN), RADIUS
    _check(sigma == F(1, 2) and 0 < r < sigma, "reflected disk")
    c2 = sigma**2 + t**2
    _check(c2 < 15**2, "need |c| < 15")
    # At most nine log series (including repeated log 2), then one floor.
    k = 2 * TERMS + 1
    log_tail = 2 * F(1, 3)**k / (k * (1 - F(1, 9)))
    _check(9 * log_tail < F(1, SCALE), "log series error")
    # log error < 2/SCALE. Along Re(z) <= 0 the exponential is 1-Lipschitz.
    # Taylor's integral remainder is <= |z|^(d+1)/(d+1)! with |z| < 15*6.
    k = DEGREE + 1
    _check(90**k * SCALE < factorial(k), "exponential series error")
    # Include two coordinate floors. For the derivative use |n^(-c)| <= 1.
    power_error = F(15 * 2 + 1 + 2, SCALE)
    derivative_error = 6 * power_error + F(2, SCALE)
    error = F(1, 10**9)
    _check(4 * J * max(power_error, derivative_error) < error, "sum error")
    h2, dh2 = _partial_sums()
    _check(h2 < (F(14, 10000) - error)**2, "need |H_J| < 0.0014")
    _check(dh2 > (F(315, 100) + error)**2, "need |H'_J| > 3.15")

    # H_J(s) = s(s+1) M_J(s) for the first J tents.
    den2 = c2 * ((sigma + 1)**2 + t**2)
    _check(200**2 < den2 < 202**2, "bounds on |c(c+1)|")
    _check((2*sigma + 1)**2 + 4*t**2 < 29**2, "bound on |2c+1|")
    partial_upper = F(14, 10000) / 200
    partial_slope = (F(315, 100) - 29 * partial_upper) / 202
    _check(partial_slope > F(155, 10000), "partial slope")

    # Each tent has area 1. Bound its integrand by the value at 4j+1.
    # The decreasing tails for x^(-5/2) and log(x) x^(-5/2) are at most
    # 1/4 of their integrals from X = 4J-3. The loop included log(X).
    X = 4 * J - 3
    _check(X >= 4, "tail monotonicity")
    tail = F(22, 10**6)
    _check(F(1, 36 * X**3) < tail**2, "need X^(-3/2)/6 < tail")
    slope_tail = (6 + F(2, 3)) * tail
    upper, lower = F(3, 100000), F(15, 1000)
    _check(partial_upper + tail < upper, "bound on |M(c)|")
    _check(partial_slope - slope_tail > lower, "bound on |M'(c)|")

    # T <= 1 gives |M''| <= 2/(1+sigma-r)^3 throughout the disk.
    curvature, contraction = F(61, 100), F(41, 100)
    _check(2 / (1 + sigma - r)**3 < curvature, "second derivative")
    _check(curvature * r < lower * contraction, "contraction bound")
    _check(upper / lower + contraction * r < r, "disk invariance")
    # M(1/2) <= 2/3. Integrating M' - M'(c) from the zero to s yields
    # |M(s)| >= (lower - curvature * r) times the distance to the zero.
    quadratic = F(1, 6000)
    _check((lower - curvature * r)**2 > quadratic * F(2, 3)**2,
           "probability lower bound")
    # Also check the alternative linear comparison on the boundary.
    remainder = F(31, 10**6)
    _check(r**2 / (1 + sigma - r)**3 < remainder, "Taylor remainder")
    _check(upper + remainder < lower * r, "Rouche inequality")
    return dict(center_real=sigma, center_imag=t, radius=r,
                value_upper=upper, slope_lower=lower, remainder_upper=remainder,
                contraction_upper=contraction, quadratic_lower=quadratic)


def main() -> None:
    proof = certify()
    print(f"Center {proof['center_real']} + {proof['center_imag']}i, radius {proof['radius']}")
    print(f"|M(c)| < {proof['value_upper']}, |M'(c)| > {proof['slope_lower']}")
    print(f"Contraction factor < {proof['contraction_upper']}")
    print(f"Boundary error < {proof['value_upper'] + proof['remainder_upper']} "
          f"< {proof['slope_lower'] * proof['radius']} < |M'(c)| r")
    print("One simple zero on the critical line in this disk, 14.125 < t < 14.145.")
    print(f"Projection probability curvature at the zero > {2 * proof['quadratic_lower']}.")


if __name__ == "__main__":
    main()
