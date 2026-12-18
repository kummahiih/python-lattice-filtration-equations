"""Reproduce the finite tables in The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning.

Run with Python 3.12, standard library only. No imports from the implementation,
files, network, floating-point arithmetic or random choices. Fractions handle
short calculations. Integer intervals at scale Q handle the million-label sums.
"""
from array import array
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt


Q = 10**28


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def ceil(a, b):
    return -((-a) // b)


def arctan(q):
    """Enclose arctan(1/q) by consecutive alternating partial sums."""
    lo = sum(Fraction((-1)**j, (2*j + 1) * q**(2*j + 1)) for j in range(32))
    return lo, lo + Fraction(1, 65 * q**65)


def target():
    a, b = arctan(5)
    c, d = arctan(239)
    lo, hi = 16*a - 4*d, 16*b - 4*c  # Machin's identity
    x, y = 6*Q / hi**2, 6*Q / lo**2
    return x.numerator // x.denominator, ceil(y.numerator, y.denominator)


LO, HI = target()  # Q / zeta(2)
check(HI - LO == 1, "zeta enclosure")


def report(label, lower, upper, claimed):
    """Both ends must be strictly inside the rounding bin printed in the paper."""
    places = len(claimed.split(".")[1])
    center = int(claimed.replace(".", "")) * (Q // 10**places)
    radius = Q // (2 * 10**places)
    check(center - radius < lower <= upper < center + radius, label)

    def digits(x):
        return f"{x // Q}.{x % Q:028d}"

    print(label, claimed, "rounded from", f"[{digits(lower)}, {digits(upper)}]")


def graph(n):
    """Full strict divisibility counts and independent first-hit marking."""
    least = array("I", [0]) * (n + 1)
    full = array("I", [0]) * (n + 1)
    primes = []
    for i in range(1, n + 1):
        fresh = i > 1 and not least[i]
        if fresh:
            primes.append(i)
            least[i] = i
        full[i] += n // i - 1
        for j in range(2*i, n + 1, i):
            full[j] += 1
            if fresh and not least[j]:
                least[j] = i
    hits = Counter(least[2:])
    thin = array("I", [0, n - 1])
    thin.extend(hits[i] if least[i] == i else 2 for i in range(2, n + 1))
    check(sum(thin) == 2*(2*n - 2 - len(primes)), "edge count")
    check(all(thin[p] >= thin[q] for p, q in zip(primes, primes[1:])), "degree order")
    return full, thin, least, primes


def check_edges():
    for n in range(2, 201):
        full, thin, least, primes = graph(n)
        previous = full
        for t in (0, 2, 3, 5, 7, n):
            if t > n:
                continue
            d = [0] * (n + 1)
            for i in range(1, n + 1):
                for j in range(2*i, n + 1, i):
                    keep = i == 1 or all(j % q for q in primes if q <= t and q < i)
                    check(keep == (i == 1 or least[j] == i or least[j] > t), "row rule")
                    if keep:
                        d[i] += 1
                        d[j] += 1
            check(all(x <= y for x, y in zip(d, previous)), "nesting")
            if t == 0:
                check(d == list(full), "full graph")
            if t == n:
                check(d == list(thin), "pruned graph")
            previous = d
        if n == 12:
            check(sum(x*x for x in full) == 258 and sum(x*x for x in thin) == 188,
                  "twelve labels")
            check(Counter(thin[1:]) == {11: 1, 6: 1, 2: 7, 1: 3},
                  "finite power sum on twelve labels")
            check(Fraction(thin[2]**2, 188) == Fraction(9, 47),
                  "conditional mass at 2 before transfer")
            thin[2] -= 1
            thin[3] += 1
            check(sum(x*x for x in thin) == 182, "transfer at twelve")
            check(Fraction(thin[2]**2, 182) == Fraction(25, 182),
                  "conditional mass at 2 after transfer")
    print("Selected stages at every N from 2 through 200 passed.")


def check_pruned_series():
    """Count first strikes in a whole period, independently of the product."""
    ps = (2, 3, 5, 7, 11, 13, 17)
    expected = (Fraction(1, 2), Fraction(1, 6), Fraction(1, 15),
                Fraction(4, 105), Fraction(8, 385), Fraction(16, 1001),
                Fraction(192, 17017))
    period = 1
    for p in ps:
        period *= p
    counts = Counter()
    for n in range(1, period+1):
        for p in ps:
            if n % p == 0:
                counts[p] += 1
                break
    fractions = tuple(Fraction(counts[p], period) for p in ps)
    check(fractions == expected, "printed least-prime series")
    remaining = Fraction(1)
    for p, b in zip(ps, fractions):
        check(b == remaining/p, "survivor density divided by prime")
        remaining -= b
    check(remaining == Fraction(period - sum(counts.values()), period),
          "unassigned residue classes")
    print("First seven least-prime densities in a period of", period,
          "integers:", *(str(b) for b in fractions))


def check_capacity():
    """All partial allocations versus every row-subset inequality on [25,36)."""
    rows = (2, 3, 5)
    block = range(25, 36)
    possible = {(0, 0, 0)}
    for n in block:
        # Keep the option of leaving n unused. Each new tuple assigns it once.
        extra = {tuple(a + (i == j) for j, a in enumerate(v))
                 for v in possible for i, p in enumerate(rows) if n % p == 0}
        possible.update(extra)
    capacities = {}
    for mask in range(1, 1 << len(rows)):
        subset = tuple(i for i in range(len(rows)) if mask & (1 << i))
        capacities[subset] = sum(any(n % rows[i] == 0 for i in subset) for n in block)
    bounded = {v for v in product(range(len(block) + 1), repeat=len(rows))
               if all(sum(v[i] for i in subset) <= count
                      for subset, count in capacities.items())}
    check(bounded == possible and len(bounded) == 84, "row inequalities versus explicit partial allocations")
    print("Feasible quota vectors on [25,36)", len(bounded))


def stages(primes):
    # r -> (last prime, F_r(2) rounded to 8 places)
    expected = {0: (0, "1.64493407"), 1: (2, "1.30842514"),
                2: (3, "1.28851363"), 3: (5, "1.28597389"),
                10: (29, "1.28484666"), 100: (541, "1.28479808")}
    w = fixed = euler = Fraction(1)
    for r, p in enumerate([0] + primes[:max(expected)]):
        if r:
            fixed += (w/p)**2
            w *= Fraction(p-1, p)
            euler *= 1 - Fraction(1, p*p)
        if r in expected:
            last, printed = expected[r]
            check(p == last, "last prime")
            a, b = fixed - w*w, w*w*euler
            lo, hi = Q*a + b*Q**2/HI, Q*a + b*Q**2/LO
            report(f"F_{r}(2)", lo // 1, ceil(hi, 1), printed)


def tv(label, d, total, printed, active=(), positive=()):
    """Sum only positive excesses. The target tail has no positive excess."""
    z = sum(x*x for x in d)
    check(z == total, f"{label} sum of squares")
    for p in active:
        a = Q * d[p]**2 * p**2
        check(a > HI*z if p in positive else a < LO*z, f"{label} sign at {p}")
    lo = hi = 0
    for i in range(1, len(d)):
        a = Q * d[i]**2
        lo += max(0, a // z - ceil(HI, i*i))
        hi += max(0, ceil(a, z) - LO // (i*i))
    report(label, lo, hi, printed)
    return lo, hi


def crossing(z, q):
    """Bracket 4*x^2 = q*M(x) with x, z, q all scaled by Q."""
    def below(m):
        # mass = 18 * Q^2 * M(m/Q)
        mass = 18*Q*z - 5*Q*Q + 18*m*m + 2*(2*Q - 3*m)**2
        return 72*m*m*Q < q*mass

    lo, hi = 2*Q // 5, Q // 2
    check(below(lo) and not below(hi), "crossing bracket")
    while hi - lo > 1:
        m = (lo + hi) // 2
        if below(m):
            lo = m
        else:
            hi = m
    return lo, hi


def limits(primes, n):
    wl = wh = lo = hi = Q
    for p in primes:
        lo += wl*wl // (Q*p*p)
        hi += ceil(wh*wh, Q*p*p)
        wl = wl*(p-1) // p
        wh = ceil(wh*(p-1), p)
    # Bound the missing primes by the integral of 1/t^2 from n to infinity.
    hi += ceil(wh*wh, Q*n)
    report("F_infinity(2)", lo, hi, "1.28479768")
    a, b = Q**2 // hi, ceil(Q**2, lo)
    report("Limiting distance", 5*(a-HI) // 4, ceil(5*(b-LO), 4), "0.21300695")
    xl = crossing(lo, LO)[0]
    xh = crossing(hi, HI)[1]
    report("Limiting row 2", xl, xh, "0.435913915")
    report("Limiting minimum", LO*Q**2 // (4*xh*xh) - HI,
           ceil(HI*Q**2, 4*xl*xl) - LO, "0.19188883")


def main():
    check_edges()
    check_pruned_series()
    check_capacity()
    n = 1_000_000
    full, thin, least, primes = graph(n)
    active = [p for p in primes if p*p <= n]
    check(len(active) == 168 and 1009 in primes and 1009**2 > n, "product witnesses")
    check(Fraction(n-1, sum(thin)) == Fraction(15873, 61000), "one walker")
    check(tuple(thin[1:4]) == (999999, 500000, 166667), "initial degrees")
    stages(primes)
    tv("Full or original waits", full, 1645447662100, "0.000307416841")
    tv("Least prime", thin, 1284801773036, "0.213003194672")
    candidates = []
    for m, z, printed in ((435914, 1250291846552, "0.191885504205"),
                          (435915, 1250292256876, "0.191885441815")):
        change = thin[2] - m
        check(6*change <= n and all(least[6*j] == 2 for j in range(1, change + 1)),
              "transfer feasible")
        v = thin[:]
        v[2] -= change
        v[3] += change
        check(all(v[p] >= v[q] for p, q in zip(primes, primes[1:])), "sorted candidate")
        candidates.append(tv(f"Move {change}", v, z, printed, active,
                             (2,) if m == 435915 else ()))
    check(n // 3 < 435915 and candidates[1][1] < candidates[0][0], "strict winner")
    report("Exact reciprocal waits", Q - sum(ceil(HI, i*i) for i in range(1, n + 1)),
           Q - sum(LO // (i*i) for i in range(1, n + 1)), "0.000000607927")
    limits(primes, n)
    print("All enclosures and sign tests passed.")


if __name__ == "__main__":
    main()
