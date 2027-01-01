"""CCXXX §§4,7. Exact checks of the rank-seven obstruction and tail constants.

Run with python -I -S research/extremal_persistence.py. No flags are listed.
"""
from fractions import Fraction as F
from math import comb, prod


def check(condition):
    if not condition:
        raise ArithmeticError("Failed extremal persistence comparison")


def planes(n, r, p):
    """Gaussian binomial from ordered independent tuples."""
    return prod(p**n - p**i for i in range(r)) // prod(p**r - p**i for i in range(r))


def seven(p):
    """Given a prime, use the unnormalized right Gram p²(I+tJ)/(1+t)."""
    t = F(7, 18)
    u = 1+t
    q = u**7 / (1 + 7*t)  # 2^(14 theta)
    check(1 < q < p**2 and q**2 < F(4, 3)**7)
    for j in range(2, 8):
        check(F(j**j, (j+1)**(j-1))**2 >= F(4, 3)**j)
    # No extra coordinate-free witnesses of ranks 1..5. At rank six
    # a primitive normal with full support has squared length >=7.
    # Equality forces signs. Unless all agree, the rank-one change
    # adds at least t*(49-25) to the squared volume.
    check(all(u**j < j+1 for j in range(1, 6)))
    check(7 <= u**6 < min(8, 7+24*t))
    mass = F(0)
    for k in range(8):
        avoid = sum((-1)**i * comb(7, i) * planes(7-i, k-i, p) for i in range(k+1))
        mass += F(p**k * avoid, planes(7, k, p))
    total = sum(p**k for k in range(8))
    cube = mass / total
    gain = F(p**6, total * planes(7, 6, p))
    return cube, cube - gain


def below(p, j, q):
    """D(j,p) < q in §7, without logarithms."""
    return ((j**j)**q.denominator
            < (j+1)**((j-1)*q.denominator)*p**(2*q.numerator))


def tails():
    """Rational certificates for the short intervals in Theorem 7.1."""
    for p, m, start, end in ((2, 1, 10, 41), (2, 2, 42, 172), (3, 1, 23, 218)):
        check(below(p, start-1, m) and not below(p, start, m))
        check(below(p, end, m+1) and not below(p, end+1, m+1))
    check(F(11, 10)**9 > 2 and F(129, 128)**127 > F(8, 3))
    for p, m, start, end, inverse, decay in (
            (2, 2, 42, 61, F(44, 100), F(71, 10)),
            (2, 2, 62, 99, F(383, 1000), F(71, 10)),
            (2, 2, 100, 172, F(1, 3), F(71, 10)),
            (3, 1, 23, 49, F(3, 4), F(6)),
            (3, 1, 50, 218, F(1, 2), F(6))):
        check(below(p, end, 1/inverse))
        b = min(i*inverse-F(p**i-1, p**(m+1)-1) for i in range(1, m+1))
        check(start*b >= m+2 and 2*start*b*b > decay)
        prefactor = 112 if p == 2 else 36
        check(F(27, 10)**decay.numerator > (10*prefactor)**decay.denominator)
    for start, end, inverse in (
            (10, 15, F(76, 100)), (16, 23, F(63, 100)),
            (24, 31, F(55, 100)), (32, 41, F(1, 2))):
        check(below(2, end, 1/inverse) and start*(inverse-F(1, 3)) >= 4)
        x = start*(inverse-F(1, 2))
        ratio = F(24**2, start+1)*F(8, 9)**start/F(67, 100)**2
        check(ratio**x.denominator < 2**(2*x.numerator))
    for m, j, b, prefactor in (
            (3, F(8, 3)*2**6, F(11, 60), 3072),
            (2, 2*3**4, F(4, 21), 4*3**5),
            (1, 2*5**2, F(1, 3), 2*5**3)):
        check(j*b >= m+2 and 2*j*b*b > 11 and 10*prefactor < F(27, 10)**11)


if __name__ == "__main__":
    tails()
    cubic, skew = seven(2)
    print(f"cube {cubic}, deformed {skew}, difference {cubic-skew}")
