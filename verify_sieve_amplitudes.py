"""Finite checks for the prime-sieve amplitude chapter. Python >= 3.10, stdlib.

Run with python -I -S -B verify_sieve_amplitudes.py. The last columns compare
floating-point sums. The analytic bound concerns truncation only.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import fsum, gcd, isqrt, lcm, pi, prod

PRIMES = (2, 3, 5, 7)
TOL = 2e-11
NEAR_ZERO = 0.5 + 14.134725141734694j


def excursion_visits(N, edges):
    """Solve for expected visit counts from the initial hub to just before return."""
    neighbors = {i: set() for i in range(1, N + 1)}
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)

    def transition(i, j):
        return F(int(j in neighbors[i]), len(neighbors[i]))

    # Augmented system [I - P_transient^T | P(1, .)] on the non-hub labels.
    labels = range(2, N + 1)
    A = [[F(int(i == j)) - transition(i, j) for i in labels] + [transition(1, j)]
         for j in labels]
    for k in range(len(A)):
        pivot = next(i for i in range(k, len(A)) if A[i][k])
        A[k], A[pivot] = A[pivot], A[k]
        A[k] = [x / A[k][k] for x in A[k]]
        for i, row in enumerate(A):
            if i != k and row[k]:
                A[i] = [x - row[k] * y for x, y in zip(row, A[k])]
    v = {1: F(1), **{j: row[-1] for j, row in zip(labels, A)}}
    assert sum(v[i] * transition(i, 1) for i in labels) == 1
    return v


def check_origins(edges, degrees, cutoff):
    """Keep ordered predecessor pairs as hidden labels of a two-walker agreement."""
    labels = range(1, len(degrees) + 1)
    gamma = {m: set() for m in labels}
    for i, j in edges:
        gamma[i].add(j)
        gamma[j].add(i)
    assert gamma[6] == ({1, 2, 3, 12} if cutoff == 0 else {1, 2})
    pairs = {m: set(product(gamma[m], repeat=2)) for m in labels}
    D, S = sum(degrees), sum(d*d for d in degrees)
    # Stationary incoming flux P(previous=i, current=m) on an existing edge.
    flux = {i: F(d, D) / d for i, d in enumerate(degrees, 1)}
    mass = {(m, i, j): flux[i] * flux[j] for m in labels for i, j in pairs[m]}
    agreement = sum(mass.values())
    assert agreement == F(S, D**2) and {x / agreement for x in mass.values()} == {F(1, S)}
    at_six = sum(mass[6, i, j] for i, j in pairs[6])
    conditional = {mass[6, i, j] / at_six for i, j in pairs[6]}
    assert conditional == {F(1, 16) if cutoff == 0 else F(1, 4)}
    rho = {(m, n): F(len(pairs[m] & pairs[n]), S) for m in labels for n in labels}
    assert all(x == F(len(gamma[m] & gamma[n])**2, S) for (m, n), x in rho.items())
    assert all(rho[m, m] == F(degrees[m-1]**2, S) for m in labels)
    assert sum(rho[m, m] for m in labels) == 1
    if cutoff == 0:
        # Change only the sign of the allowed history (arrival, origin, origin) = (3,1,1).
        assert rho[2, 3] == F(9, 258)
        phase = {ij: -1 if ij == (1, 1) else 1 for ij in pairs[3]}
        altered = sum(phase[ij] for ij in pairs[2] & pairs[3])
        assert F(altered, S) == F(7, 258)
        assert F(sum(z*z for z in phase.values()), S) == rho[3, 3]
        print("  Phase flip at (3,1,1): rho(2,3) changes from 9/258 to 7/258")
    purity = sum(x**2 for x in rho.values())
    print(f"  origins(6)={sorted(gamma[6])}  pairs={len(pairs[6])}  "
          f"P(pair|6)={next(iter(conditional))}  P(6|agree)={at_six / agreement}")
    print(f"  rho(2,3)={rho[2,3]}  trace=1  purity={purity} ({float(purity):.10f})")


def lcm_count(k):
    """Count ordered pairs with lcm k from the prime exponents of k."""
    count, p = 1, 2
    while p*p <= k:
        a = 0
        while k % p == 0:
            a += 1
            k //= p
        count *= 2*a + 1
        p += 1
    return count * (3 if k > 1 else 1)


def check_purity():
    counts = Counter(lcm(i, j) for i in range(1, 101) for j in range(1, 101))
    assert all(counts[k] == lcm_count(k) for k in range(1, 101))
    # Cancel powers of pi in zeta(4)^3 / (zeta(8) zeta(2)^2).
    exact = F(9450 * 6**2, 90**3)
    assert exact == F(7, 15)
    K, Z = 10000, pi**2 / 6
    partial = fsum(lcm_count(k) / k**4 for k in range(1, K + 1)) / Z**2
    tail = 1 / (K * Z**2)  # lcm_count(k) <= k^2
    assert 0 < float(exact) - partial < tail
    print(f"Purity by lcm <= {K}: {partial:.14f}  limit={exact}  tail <= {tail:.6g}")


def check_graph():
    """Compare row filtering with assigning the incoming arrows at each target."""
    N = 12
    for cutoff, expected in [(0, 258), (2, 188), (3, 188)]:
        processed = [p for p in PRIMES if p <= cutoff]
        rows = {(1, n) for n in range(2, N + 1)}
        for m in range(2, N + 1):
            for n in range(2 * m, N + 1, m):
                if all(n % p for p in processed if p < m):
                    rows.add((m, n))
        targets = set()
        for n in range(2, N + 1):
            targets.add((1, n))
            divisors = [d for d in range(2, n) if n % d == 0]
            if divisors and divisors[0] <= cutoff:
                divisors = divisors[:1]
            targets.update((d, n) for d in divisors)
        assert rows == targets
        degrees = [sum(i in edge for edge in rows) for i in range(1, N + 1)]
        assert sum(d * d for d in degrees) == expected
        v = excursion_visits(N, targets)
        assert v[1] == 1 and all(v[i] == F(d, N - 1) for i, d in enumerate(degrees, 1))
        norm2 = sum(x**2 for x in v.values())
        assert norm2 == F(expected, 121)
        print(f"N={N}  cutoff={cutoff}  degrees={degrees}  sum(d^2)={expected}  "
              f"E[V_6]={v[6]}  sum(v^2)={norm2}")
        check_origins(rows, degrees, cutoff)


def walk_convergence():
    """Count both endpoints of every strict divisibility edge before pruning."""
    print("\nUnpruned excursions and the two-walker conditional hub probability")
    print("      N          E[V_6]        sum(v^2)           P_hub        sum(v^3)")
    for N in (12, 100, 1000, 10000, 100000, 1000000):
        d = [0] * (N + 1)
        for i in range(1, N // 2 + 1):
            for j in range(2 * i, N + 1, i):
                d[i] += 1
                d[j] += 1
        assert d[1] == N - 1 and d[6] == N // 6 + 2
        v6 = F(d[6], N - 1)
        squares = sum(x * x for x in d)
        H2 = F(squares, (N - 1)**2)
        hub = F(d[1]**2, squares)
        H3 = F(sum(x**3 for x in d), (N - 1)**3)
        assert H2 * hub == 1
        print(f"{N:7}" + "".join(f"{float(x):16.10f}" for x in (v6, H2, hub, H3)))
    print()


def check_decoder():
    """Exact two-walker ratios from the stage-two example, paper sections 3-4."""
    ratios = [F(1, d) for d in (4, 36, 225, 441)]
    roots = [F(isqrt(x.numerator), isqrt(x.denominator)) for x in ratios]
    assert [a * a for a in roots] == ratios
    R, primes, tests = F(1), [], []
    for a, following in zip(roots, roots[1:]):
        p, test = R / a, (R - a) / following
        tests.append(test)
        if test.denominator != 1:
            break
        assert p.denominator == 1
        primes.append(int(p))
        R -= a
    assert primes == [2, 3] and tests == [3, 5, F(28, 5)] and R == F(1, 3)
    assert [R / a for a in roots[len(primes):]] == [5, 7]
    n = 300
    restored = F(1)
    for p in primes:
        while n % p == 0:
            n //= p
            restored /= p
    assert n == 25 and R / n == F(1, 75)
    restored *= F(1, 75) / R  # Remove the survivor scale from the rough row.
    assert restored == F(1, 300)
    print(f"Decoder  T={', '.join(map(str, tests))}  W_2={R}  restored={restored}")


def mask(r):
    Q, q = prod(PRIMES[:r]), PRIMES[r]
    L = Q * q**2
    m = [int(gcd(a, Q) == 1) * (1 - (q + 1) * (a % q == 0) + q * (a % q**2 == 0))
         for a in range(L + 1)]
    assert m[0] == m[L] == 0 and m == m[::-1]
    assert sum(m) == sum(a * x for a, x in enumerate(m)) == 0
    C = F(sum(abs(x) * (2 * a - L)**2 for a, x in enumerate(m)), 8)
    return L, [(a, x) for a, x in enumerate(m) if x], C


def csum(values):
    return complex(fsum(z.real for z in values), fsum(z.imag for z in values))


def zeta_euler(s, terms):
    """Euler transform of the alternating eta series using scaled differences."""
    d = [n**(-s) for n in range(1, terms + 1)]
    terms_eta = []
    while d:
        terms_eta.append(d[0] / 2)
        d = [(a - b) / 2 for a, b in zip(d, d[1:])]
    return csum(terms_eta) / (1 - 2**(1 - s))


def compare(r, s, J, zeta):
    L, support, C = mask(r)
    q = PRIMES[r]
    reference = (1 - q**(1 - s)) * prod(1 - p**(-s) for p in PRIMES[:r+1]) * zeta
    direct, reflected = [], []
    for j in range(J):
        base = j * L
        center = (base + L // 2)**(-s)
        for a, weight in support:  # Zero weights give h=0, including a=L.
            n, mirror = base + a, base + L - a
            val = n**(-s)
            direct.append(weight * val)
            h = n * weight * (val + mirror**(-s) - 2 * center) / 2
            reflected.append(h / n)
    H = csum(direct)
    assert abs(H - csum(reflected)) <= TOL
    sigma = s.real
    bound = float(C) * abs(s * (s + 1)) / ((1 + sigma) * L) * ((J - 1) * L + 1)**(-1 - sigma)
    error = abs(H - reference)
    assert error <= bound + TOL, (r, s, J, error, bound)
    print(f"{r:2} {J:7} {J*L:8} {abs(H):14.7e} {error:13.6e} {bound:13.6e}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    check_graph()
    check_purity()
    walk_convergence()
    check_decoder()
    for r in range(4):
        L, support, C = mask(r)
        assert C == (1, 192, 72400, 60799200)[r]
        print(f"Mask r={r}  L={L}  nonzero={len(support)}  C={C}")
    print(f"Absolute rounding allowance {TOL:g} (empirical, separate from the tail bound)")
    for s in (2 + 0j, 0.5 + 3j, NEAR_ZERO):
        zeta = zeta_euler(s, 128)
        assert abs(zeta - zeta_euler(s, 96)) <= TOL
        if s == 2:
            assert abs(zeta - pi**2 / 6) <= TOL
        print(f"\ns={s}\n r       J      J*L            |H|       |error|    tail bound")
        if s == NEAR_ZERO:
            for J in (10, 100, 1000, 10000):
                compare(0, s, J, zeta)
        for r in range(3):
            compare(r, s, 100000 // mask(r)[0], zeta)
    print("All checks passed.")


if __name__ == "__main__":
    main()
