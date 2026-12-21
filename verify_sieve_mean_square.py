"""Finite checks for Chapter CXCIII, using only integers and rational numbers.

Run with python -I -S -B verify_sieve_mean_square.py on Python 3.10+.
These checks cover graph counts, finite digits, meeting histograms, jumps
and integrals up to K. The limits and Fourier arguments are on paper.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise, product
from math import floor


def _check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def _sieve_edges(N):
    """Direct strict divisibility edges and let row 2 claim its targets."""
    edges = {(a, b) for a in range(1, N) for b in range(2*a, N+1, a)}
    claimed = {b for a, b in edges if a == 2}
    kept = {(a, b) for a, b in edges if a <= 2 or b not in claimed}
    return edges, kept


def _graph(N):
    edges, kept = _sieve_edges(N)
    degrees = Counter(v for edge in edges for v in edge)
    rows = {n: [] for n in range(3, N+1, 2)}
    for a, b in sorted(edges):
        # The hub enters n directly. Every other eligible arrow is reversed.
        n, origin = (b, a) if a == 1 else (a, b)
        if n in rows:
            rows[n].append((origin, (a, b) in kept))
    return degrees, rows


def _counts(row):
    reports = [bit for _, bit in row]
    same = sum(a == b for a, b in product(reports, repeat=2))
    return reports.count(True), reports.count(False), same, len(row)**2 - same


def row_counts(N, n, *, hub=True):
    """Return retained, deleted, same-status and different-status counts.

    The last two entries count ordered pairs, allowing repeated origins.

    >>> row_counts(12, 3)
    (2, 2, 8, 8)
    >>> row_counts(12, 3, hub=False)
    (1, 2, 5, 4)
    """
    if not 3 <= n <= N or n % 2 == 0:
        raise ValueError("the arrival must be an odd non-hub label")
    _, rows = _graph(N)
    return _counts(rows[n] if hub else rows[n][1:])


def _check_histories():
    excess = {}
    for N in range(3, 65):
        degrees, rows = _graph(N)
        H = sum(degrees.values())
        flux = {i: F(deg, H) / deg for i, deg in degrees.items()}
        for n, row in rows.items():
            case = f"N={N}, n={n}"
            L = N // n
            _check([i for i, _ in row] == [1, *range(2*n, N+1, n)], case)
            R, D, same, different = _counts(row)
            _check((R, D) == ((L+1)//2, L//2), case)
            B = same - different
            _check(B == L - 2*(N//(2*n)), case)
            # Compute the joint masses using the actual predecessor labels.
            mass = Counter()
            for (i, a), (j, b) in product(row, repeat=2):
                mass[a, b] += flux[i] * flux[j]
            _check(mass[True, True] == F(R, H)**2, case)
            _check(mass[False, False] == F(D, H)**2, case)
            _check(mass[True, False] + mass[False, True] == 2*F(R, H)*F(D, H), case)
            _check(F(R, H) - F(D, H) == F(B, H), case)
            _, _, same0, different0 = _counts(row[1:])
            _check(same0 - different0 == 1 - B, f"hub control at {case}")
            excess[N, n] = B
    _check([excess[12, n] for n in range(3, 12, 2)] == [0, 0, 1, 1, 1], "N=12")
    return excess


def _check_filter_control():
    """Including all neighbors at composite arrival 9 destroys the bit."""
    edges, kept = _sieve_edges(12)
    all_origins = [(b if a == 9 else a, (a, b) in kept)
                   for a, b in sorted(edges) if 9 in (a, b)]
    _check(all_origins == [(1, True), (3, True)], "neighbors of 9")
    _check(row_counts(12, 9) == (1, 0, 1, 0), "selected origins of 9")
    _check(_counts(all_origins) == (2, 0, 4, 0), "extra divisor control")


def meeting_histogram(N):
    """Conditional distribution in the arrival ratio, spread over equal cells.

    Both walkers must use the leftover origin of the same selected row.
    Return {label: (left, right, density)} for occupied half-open cells.

    >>> meeting_histogram(12)[9]
    (Fraction(2, 3), Fraction(5, 6), Fraction(2, 1))
    """
    if not isinstance(N, int) or N < 3:
        raise ValueError("use an integer N >= 3")
    degrees, rows = _graph(N)
    H = sum(degrees.values())
    mass = {}
    for n, row in rows.items():
        # In origin order each deleted edge pairs with its retained predecessor.
        for j in range(1, len(row), 2):
            _check(row[j-1][1] and not row[j][1], "retained/deleted pair")
        if len(row) % 2:
            i, retained = row[-1]
            _check(retained, "leftover origin")
            flux = F(degrees[i], H) / degrees[i]
            mass[n] = flux**2
    total = sum(mass.values())
    _check(total == F(len(mass), H**2) > 0, "unconditional meeting mass")
    width = F(2, N)
    return {n: (F(n-1, N), F(n+1, N), p / total / width)
            for n, p in mass.items()}


def _check_histograms(excess):
    cases = 0
    for N in range(3, 65):
        cells = meeting_histogram(N)
        occupied = {n for n in range(3, N+1, 2) if excess[N, n]}
        _check(cells.keys() == occupied, "histogram support from ordered pairs")
        M = F(2*len(occupied), N)
        previous = mass = F(0)
        for n, (left, right, density) in cells.items():
            _check(previous <= left and (left + right)/2 == F(n, N), "cell position")
            _check(right - left == F(2, N) and density*M == 1, "cell density")
            mass += (right - left)*density
            previous = right
        # The largest odd label is occupied. Its full cell can extend past one.
        _check(previous == 1 + F(N % 2, N), "upper histogram endpoint")
        _check(mass == 1, "conditional histogram mass")
        cases += 1
    return cases


def digit_sum(y, depth):
    """Read the first depth fractional bits by doubling a nonnegative rational.

    >>> digit_sum(F(12, 5), 3)
    Fraction(3, 8)
    """
    if y < 0 or depth < 0:
        raise ValueError("y and depth must be nonnegative")
    y = F(y)
    digits = 0
    for _ in range(depth):
        y *= 2
        digits = 2*digits + floor(y) % 2
    return F(digits, 2**depth)


def _check_digits(excess):
    # Read the same row at successive doubled graph sizes, without using floors.
    prefixes = 0
    for N, n in excess:
        m, bits = N, 0
        while (2*m, n) in excess:
            m *= 2
            bits = 2*bits + excess[m, n]
            _check(F(bits, m//N) == F(m//n, m//N) - N//n, f"row {n}, {N} to {m}")
            prefixes += 1
    # Include endpoints with terminating binary expansions and values below 1.
    for q in range(1, 18):
        for p in range(2*q+1):
            y = F(p, q)
            for j in (0, 1, 3, 8, 17):
                total = digit_sum(y, j)
                _check(total == F(floor(2**j*y), 2**j) - floor(y), "digit identity")
                _check(0 <= y - floor(y) - total < F(1, 2**j), "digit remainder")
    return prefixes


def _partition(d, end):
    """Integrate by splitting at every jump of either floor, even if they overlap.

    Return A and the multiplicities of q in A - 2*d*sum(log q).
    """
    lam = 1 + d
    cuts = {F(0), F(end)}
    for slope in (F(1), lam):
        cuts.update(j / slope for j in range(1, floor(end*slope)+1))
    A, logs = F(0), Counter()
    for left, right in pairwise(sorted(cuts)):
        mid = (left + right) / 2
        m = floor(lam*mid) - floor(mid)
        # Integrate (d - m/y)^2 on this open interval. At zero, m = 0.
        A += d*d*(right - left)
        if m:
            A += m*m*(1/left - 1/right)
            logs[right/left] += m
    return A, logs


def _formula(d, end):
    harmonic = sum(F(1, n) for n in range(1, end+1))
    return d*d*end + d*harmonic, Counter({1 + d: end})


def _bounds(d, terms):
    """Enclose all logarithms by 24 odd powers and a geometric tail."""
    A, logs = terms
    lo = hi = A
    for q, count in logs.items():
        w = (q-1) / (q+1)
        _check(0 < w < 1 and count > 0, "log expansion domain")
        lower = 2*sum(w**j / j for j in range(1, 49, 2))
        upper = lower + 2*w**49 / (49*(1-w*w))
        lo -= 2*d*count*upper
        hi -= 2*d*count*lower
    return lo, hi


def jump_bounds(d):
    """Return K and rational bounds for the integral up to K, excluding its tail.

    Here lambda = 1 + d, K = floor(1/d) and f is the fractional part.
    The integrand is (f(lambda*y) - f(y))**2 / y**2.

    >>> K, lo, hi = jump_bounds(F(1, 10))
    >>> K, F(202276, 10**6) < lo < hi < F(202277, 10**6)
    (10, True)
    """
    d = F(d)
    if not 0 < d <= 1:
        raise ValueError("expected 0 < d <= 1")
    K = floor(1/d)
    terms = _partition(d, K)
    # Compare both the rational part and every logarithm before rounding.
    _check(terms == _formula(d, K), f"jump formula for d={d}")
    lo, hi = _bounds(d, terms)
    _check(0 < lo < hi < terms[0], f"omitted cross term for d={d}")
    _check(hi - lo < F(1, 10**18), "insufficient log precision")
    return K, lo, hi


def jump_gram(X, T):
    """Short-row integer diagonals and mixed sum for b and the fractional part.

    Only interior jumps are included. Both diagonal entries coincide.
    """
    if not isinstance(X, int) or X < 4 or T < 2:
        raise ValueError("use an integer X >= 4 and T >= 2")
    diagonal = mixed = 0
    for n in range(3, 2*X, 2):
        if X > n*T:
            continue
        left, right = X//n, (2*X-1)//n
        diagonal += right - left
        mixed += left % 2 - right % 2
    return diagonal, mixed


def _check_windows(excess):
    visits = Counter()
    for X in range(4, 33):
        for T in (2, F(5, 2), 3, 5, X):
            bb = ff = bf = 0
            for n in range(3, 2*X, 2):
                if X > n*T:
                    continue
                prev = excess.get((X, n), 0)
                for N in range(X+1, 2*X):
                    value = excess.get((N, n), 0)
                    db = value - prev
                    prev = value
                    # Reconstruct the integer part from observed rows only.
                    m, unit, whole = N, 1, 0
                    while m >= n:
                        whole += unit*excess[m, n]
                        m //= 2
                        unit *= 2
                    _check(whole == N//n, "halving reconstruction")
                    df = (N-1)//n - whole
                    bb += db*db
                    ff += df*df
                    bf += db*df
            count, mixed = jump_gram(X, T)
            _check((bb, ff, bf) == (count, count, mixed), "window Gram entries")
            visits[X, T] += 1
    repeated = {pair: count for pair, count in visits.items() if count > 1}
    _check(len(visits) == 144 and repeated == {(5, 5): 2}, "window coverage")
    return visits.total(), len(visits)


def _bit_jumps(excess, X):
    """Count interior, left and right jumps over all zero-extended bit rows."""
    interior = left = right = 0
    for n in range(3, 2*X, 2):
        bits = [excess[N, n] if N >= n else 0 for N in range(X, 2*X)]
        left += bits[0]
        right += bits[-1]
        interior += sum(a != b for a, b in pairwise(bits))
    return interior, left, right


def _check_worked_example(excess):
    """Check Section 3 on each graph before grouping the interior changes."""
    for n, events, counts, mixed in (
        (3, (12, 15, 18, 21), ((2, 2), (3, 2), (3, 3), (4, 3)), -1),
        (5, (12, 15, 20), ((1, 1), (2, 1), (2, 2)), 0),
    ):
        changes = tuple(N for N in range(13, 24)
                        if excess[N, n] != excess[N-1, n])
        _check(changes == events[1:], "interior changes")
        _check(tuple(row_counts(N, n)[:2] for N in events) == counts, "origin classes")
        jumps = [excess[N, n] - excess[N-1, n] for N in changes]
        # At a multiple the continuous fractional-part signal jumps down by one.
        _check(all(N % n == 0 for N in changes), "fractional resets")
        _check(-sum(jumps) == mixed, "signed jump products")
        print(f"  n={n}  sizes={events}  bits={tuple(excess[N, n] for N in events)}"
              f"  interior jumps={len(changes)}  mixed={mixed}")
    table = tuple(jump_gram(12, T) for T in (2, 4, 16))
    _check(table == ((10, -4), (15, -5), (15, -5)), "Section 3 table")
    print(f"  (squares, mixed) at T=2,4,16: {table}")
    interior, left, right = _bit_jumps(excess, 12)
    _check((interior, left, right) == (15, 3, 8), "full bit jump counts")
    print(f"  All bit rows: {interior} interior, {left} left and {right} right jumps.")


def _check_rescaled_tail():
    # The residual identity for the overlapping region u >= 1 in the paper.
    cases = 0
    for x in (F(1), F(5, 2), F(7, 3), F(10), F(103, 10)):
        for j in range(17, 103):
            u = F(j, 17)
            z, a, b = u % 1, (x*u) % 1, ((x+1)*u) % 1
            _check((b-a)**2 == z*(1-z) + (1-2*z)*(a-b), "tail identity")
            cases += 1
    return cases


def main():
    excess = _check_histories()
    prefixes = _check_digits(excess)
    print(f"Graphs N=3..64: {len(excess)} odd rows, pair roots and no-hub controls passed.")
    _check_filter_control()
    print("At N=12, n=9 the extra divisor 3 changes the retained count from 1 to 2.")
    print(f"Meeting histograms: {_check_histograms(excess)} conditional laws passed.")
    print(f"Dyadic sums: {prefixes} graph prefixes and the rational digit checks passed.")
    print("Section 3, 12 <= x < 24")
    _check_worked_example(excess)
    cases, distinct = _check_windows(excess)
    print(f"Finite windows: {cases} jump Gram comparisons passed "
          f"({distinct} distinct pairs, X=5 and T=5 repeated).")
    print(f"Overlapping region: {_check_rescaled_tail()} rational identities passed.")
    print("Jump integral through K (strict rational bounds)")
    for d in (F(1), F(2, 3), F(1, 2), F(2, 7), F(1, 10), F(1, 100)):
        K, lo, hi = jump_bounds(d)
        scale = 10**12
        lower = floor(scale*lo)
        _check(lower + 1 > scale*hi and hi < 1, "decimal enclosure")
        print(f"  d={str(d):>5}  K={K:3}   0.{lower:012} < J_K < 0.{lower+1:012}")
    # Extending the same disjoint-jump formula past K misses an overlap.
    d = F(1, 10)
    correct = _bounds(d, _partition(d, 11))
    wrong = _bounds(d, _formula(d, 11))
    _check(correct[0] > wrong[1], "overlapping jumps went undetected")
    print("Controls rejected the missing cross term and extending K=10 to 11.")
    print("All checks passed.")


if __name__ == "__main__":
    main()
