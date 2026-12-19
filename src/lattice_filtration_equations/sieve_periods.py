"""CLXXXIX. Exact finite checks for the least-prime supports 3 and q.

An entry (a,b,...) represents ζ_N^a + ζ_N^b + ... before normalization.
The tests for vanishing use integer Ramanujan sums. The lattice calculation
uses polynomial remainders separately.
"""
from collections import Counter
from itertools import product
from math import gcd

from sympy import Matrix, Poly, Symbol, ZZ, cyclotomic_poly, divisors, mobius


Word = dict[int, tuple[int, ...]]
# Smallest example of each case. The ambient dimensions grow as primorials.
PERIODS = {5: 30, 7: 210, 11: 2310}


def _period(q: int) -> int:
    if type(q) is not int or q not in PERIODS:
        raise ValueError("This finite replay covers q = 5, 7, 11")
    return PERIODS[q]


def _sine_pair(u: int, s: int, n: int, p: int, k: int) -> tuple[int, int]:
    """Two powers representing 2i sin(2π k u_p / p), with CRT scaling."""
    coordinate = u * pow(s // p, -1, p) % p
    exponent = (n // p) * k * coordinate
    return exponent % n, (n//2 - exponent) % n


def example(q: int, *, flat: bool = False) -> tuple[int, Word, Word]:
    """Give the shortest construction in the chapter for the selected case."""
    m = _period(q)
    if type(flat) is not bool:
        raise ValueError("Expected a Boolean choice of magnitudes")
    cells = {5: 6, 7: 2, 11: 1}[q]
    if flat and q > 5:
        cells = 3
    n, s = m*cells, m//q
    first = {x: (0,) for x in range(3, n, 6)}
    second = {}
    for t, u in product(range(cells), range(s)):
        if gcd(u, s) != 1:
            continue
        x = m*t + q*u
        if q == 5:
            terms = (t % 2 * (n//2),)
        elif flat:
            terms = (0,) if u % 5 in (1, 2) else (n//2,)
        elif q == 7:
            # Both rows are 7 or 77 plus 42*j. Inner entries are -τ.
            j = (q*u - (7 if u % 6 == 1 else 77)) // 42
            base = (0,) if j in (0, 3) else (n//2 + n//5, n//2 - n//5)
            terms = tuple((e + t*(n//2)) % n for e in base)
        else:
            f = _sine_pair(u, s, n, 5, 1)
            g = _sine_pair(u, s, n, 7, 3)
            terms = tuple((a+b) % n for a, b in product(f, g))
        second[x] = terms
    return n, first, second


def _ramanujan(n: int) -> list[int]:
    """c_n(h) = sum of d μ(n/d) over common divisors d of n and h."""
    values = [0]*n
    for d in divisors(n):
        weight = d * int(mobius(n//d))
        if weight:
            for h in range(0, n, d):
                values[h] += weight
    return values


def _zero(terms: Counter, trace: list[int]) -> bool:
    # Trace of the squared modulus. Each summand over conjugates is nonnegative.
    return sum(a*b*trace[(i-j) % len(trace)] for i, a in terms.items()
               for j, b in terms.items()) == 0


def failed_moments(n: int, first: Word, second: Word, *,
                   position: int = 1, phase: int = 1) -> tuple:
    """Check orthogonal error images (98 zeros at the default radii).

    Return (source, target, position difference, phase difference) failures.
    This is stronger than general Knill–Laflamme. Check occupied amplitudes
    first, so that a zero word or a cancelling representation cannot pass.
    """
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive dimension")
    if any(type(r) is not int or r < 0 for r in (position, phase)):
        raise ValueError("Expected nonnegative integer error radii")
    trace = _ramanujan(n)
    words = first, second
    for w in words:
        if not w:
            raise ValueError("Empty word")
        for x, terms in w.items():
            if (type(x) is not int or not 0 <= x < n or type(terms) is not tuple
                    or any(type(a) is not int or not 0 <= a < n for a in terms)
                    or _zero(Counter(terms), trace)):
                raise ValueError("Invalid site or vanishing amplitude")
    bad = []
    shifts = range(-2*position, 2*position+1)
    phases = range(-2*phase, 2*phase+1)
    for i, j, h, d in product(range(2), range(2), shifts, phases):
        if i == j and h == d == 0:
            continue
        terms = Counter((a-b+d*x) % n for x, amps in words[i].items()
                        for b in words[j].get((x+h) % n, ()) for a in amps)
        if not _zero(terms, trace):
            bad.append((i, j, h, d))
    return tuple(bad)


def crossing_matrix(q: int, cells: int) -> Matrix:
    """Five Fourier tests on rational +2 crossing products, ordered by cell."""
    m = _period(q)
    if type(cells) is not int or cells <= 0:
        raise ValueError("Expected a positive number of periods")
    s = m//q
    stride = s//6
    # q*u is reached from class 3 if and only if q*u = 5 mod 6.
    base = 5*q % 6  # q is its own inverse modulo 6
    indices = [t*stride + j for t in range(cells) for j in range(stride)
               if gcd(base+6*j, s) == 1]
    order = cells*stride
    x = Symbol("x")
    phi = Poly(cyclotomic_poly(order, x), x, domain=ZZ)
    powers = [Poly(x**i, x, domain=ZZ).rem(phi) for i in range(order)]
    return Matrix([[powers[d*i % order].nth(k) for i in indices]
                   for d in range(-2, 3) for k in range(phi.degree())])


def main() -> None:
    for q in PERIODS:
        print("Prime", q)
        for flat in (False, True):
            n, u, v = example(q, flat=flat)
            failures = failed_moments(n, u, v)
            print("  flat" if flat else "  unrestricted", n//PERIODS[q],
                  "periods,", n, "levels,", len(failures), "failed moments")
            if failures:
                raise ArithmeticError(failures)
        nullities = []
        for cells in range(1, 4):
            matrix = crossing_matrix(q, cells)
            nullities.append(matrix.cols - matrix.rank())
        print("  rational kernel dimensions at 1, 2, 3 periods:", nullities)


if __name__ == "__main__":
    main()
