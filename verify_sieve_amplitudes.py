"""Finite checks for the prime-sieve amplitude chapter. Python >= 3.10, stdlib.

Run with python -I -S -B verify_sieve_amplitudes.py. The last columns compare
floating-point sums. The analytic bound concerns truncation only.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import fsum, gcd, isqrt, lcm, pi, prod
from math import log, sqrt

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
    stages = {}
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
        stages[cutoff] = rows
        degrees = [sum(i in edge for edge in rows) for i in range(1, N + 1)]
        assert sum(d * d for d in degrees) == expected
        v = excursion_visits(N, targets)
        assert v[1] == 1 and all(v[i] == F(d, N - 1) for i, d in enumerate(degrees, 1))
        norm2 = sum(x**2 for x in v.values())
        assert norm2 == F(expected, 121)
        print(f"N={N}  cutoff={cutoff}  degrees={degrees}  sum(d^2)={expected}  "
              f"E[V_6]={v[6]}  sum(v^2)={norm2}")
        check_origins(rows, degrees, cutoff)
    check_sieve_surplus(N, stages[0], stages[2])


def check_sieve_surplus(N, full, retained):
    """Enumerate predecessor pairs on the original graph, before deleting edges."""
    def excess(bits):
        return sum(1 if a == b else -1 for a, b in product(bits, repeat=2))

    # Restrict both graphs to each prefix. Processing 2 commutes with restriction.
    for cap in range(3, N + 1):
        neighbors = {n: set() for n in range(1, cap + 1)}
        for i, j in full:
            if j <= cap:
                neighbors[i].add(j)
                neighbors[j].add(i)
        anchored, upper_only = [], []
        for n, origins in neighbors.items():
            # With all origins, a binary split is specified up to size by k.
            d = len(origins)
            minimum = min((k - (d-k))**2 for k in range(d + 1))
            L = cap // n
            assert minimum == d % 2
            assert (minimum != L % 2) == (isqrt(n)**2 == n)
            if n == 1 or n % 2 == 0:
                continue
            assert 1 in origins and (1, n) in retained
            bits = [(n, j) in retained for j in origins if j > n]
            row = [True] + bits
            assert (row.count(True), row.count(False)) == ((L + 1)//2, L//2)
            anchored.append(excess(row))
            upper_only.append(excess(bits))
            assert anchored[-1] == L % 2
            assert upper_only[-1] == 1 - anchored[-1]
        if cap == 12:
            assert anchored == [0, 0, 1, 1, 1] and upper_only == [1, 1, 0, 0, 0]
            print(f"N=12  n=3,5,7,9,11  pair excess={anchored}  without hub={upper_only}")


def scale_counts(N):
    """Count the two unit-excess supports and their intersection at scale two."""
    a = b = common = 0
    for n in range(3, 2*N + 1, 2):
        x, y = (N // n) % 2, ((2*N) // n) % 2
        a += x
        b += y
        common += x * y
    return a, b, common


def check_scale_affinity():
    """Compare discrete root affinities with the continuous integral at log 2."""
    # floor(y) and floor(2y) are both odd on [2j+3/2, 2j+2).
    # Integrate y^(-2) there. The alternating harmonic and Leibniz series
    # give the closed form below. The uncounted integral is at most 1/(2J+1).
    mass = log(2)
    intersection = 1.5 * mass - pi/4
    J = 16384
    partial = fsum(2/(4*j+3) - 2/(4*j+4) for j in range(J))
    assert 0 < intersection - partial < 1/(2*J+1)
    limit = intersection / (sqrt(2) * mass)
    print("\nScale two     N       M_N      M_2N    common     affinity")
    for N in (12, 100, 10000, 1000000):
        a, b, common = scale_counts(N)
        if N == 12:
            assert (a, b, common) == (3, 7, 1)
        # On each of K intervals the odd mesh has discrepancy <= 2/N.
        # Omitting 1 costs <= 2/N. Both remaining tails are in [0,1/(2K+1)].
        K = isqrt(N) // 2
        error = 2*(K+1)/N + 1/(2*K+1)
        assert max(abs(2*a/N - mass), abs(b/N - mass),
                   abs(2*common/N - intersection)) <= error + TOL
        affinity = common / sqrt(a*b)
        print(f"        {N:7} {a:9} {b:9} {common:9} {affinity:13.10f}")
    assert abs(affinity - limit) < 0.00005
    print(f"  Continuous affinity at log 2 = {limit:.12f}")


def check_scale_spectrum():
    """Integrate the log-scale root over its individual occupied intervals."""
    J = 8192
    K = 2*J + 1
    norm = sqrt(log(2))
    print("Scale spectrum     t       interval power       Euler power    amplitude tail")
    for s in (0.5 + 0j, 0.5 + 3j, NEAR_ZERO):
        boxes = [((2*j+1)**(-s) - (2*j+2)**(-s))/s for j in range(J)]
        # On [K,infinity), replace the indicator by 1/2. Their difference
        # has primitive starting at K bounded by 1/2. Integrate by parts
        # against y^(-s-1) to bound the remaining amplitude error.
        amplitude = (csum(boxes) + K**(-s)/(2*s)) / norm
        tail = abs(s+1) * K**(-s.real-1) / (2*(s.real+1)*norm)
        eta = (1 - 2**(1-s)) * zeta_euler(s, 128)
        reference = eta / (s * norm)
        assert abs(amplitude - reference) <= tail + TOL
        print(f"         {s.imag:11.6f} {abs(amplitude)**2:19.10e} "
              f"{abs(reference)**2:17.10e} {tail:17.6e}")


def root_energy(K, t):
    """Accumulate the odd-row root vectors without a zeta evaluation.

    Row n is occupied on [n, 2n), [3n, 4n), ... in the cutoff.
    Range additions give the normalization, then prefix sums let each
    coordinate accumulate its intervals. Both passes cost O(K log K).
    """
    def intervals():
        for n in range(3, K + 1, 2):
            for left in range(n, K + 1, 2*n):
                yield n, max(4, left), min(left + n, K + 1)

    changes = [0] * (K + 2)
    for _, left, right in intervals():
        changes[left] += 1
        changes[right] -= 1
    prefix = [0j] * (K + 2)
    count = 0
    for N in range(4, K + 1):
        count += changes[N]
        prefix[N+1] = prefix[N] + N**complex(-1, -t) / sqrt(count)
    sums = [0j] * (K + 1)
    for n, left, right in intervals():
        sums[n] += prefix[right] - prefix[left]
    return fsum(abs(z)**2 for z in sums)


def check_cutoff_measurements():
    """Compare the fast sum with the real Gram formula at small cutoffs."""
    from math import cos

    K = 36
    rows = {N: {n for n in range(3, N+1, 2) if (N//n) % 2}
            for N in range(4, K+1)}
    for t in (0.0, 3.0, NEAR_ZERO.imag):
        direct = fsum(len(a & b) * cos(t * log(N/M)) / (N*M*sqrt(len(a)*len(b)))
                      for N, a in rows.items() for M, b in rows.items())
        assert abs(root_energy(K, t) - direct) < TOL
    # Truncate the binary expansion of the fractional part at each row.
    for N in rows:
        for n in range(3, 2*K, 2):
            partial = 0
            for j in range(1, 9):
                partial = 2 * partial + ((N << j) // n) % 2
                assert partial * n + (N << j) % n == (N % n) << j
    for k in (100, 1000, 10000):
        print(f"  K={k:5}  E(0)={root_energy(k, 0.0):.8f}  "
              f"E(near zero)={root_energy(k, NEAR_ZERO.imag):.8f}")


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
    check_scale_affinity()
    check_scale_spectrum()
    check_cutoff_measurements()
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
