"""Finite checks for the dyadic probability-root jump lattice (Python 3.10+).

Run: python -I -S -B verify_root_tower.py
No project imports, downloads, floating point or assertions. The quarter-step
check below is the finite part of the window bound. The matrix checks are
small independent examples, not a proof of the general filtration theorem.
"""

from fractions import Fraction as F
from math import prod


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def mesh_counts(a, p):
    """Count events at y=a/4, cutoff p, using strict integer inequalities."""
    odd = even = 0
    for n in range(3, (a + 1) // 2, 2):
        if 4 * n * p < a:
            continue
        for k in range(1, 2 * p):
            if a < 4 * n * k < 2 * a:
                if k % 2:
                    odd += 1
                else:
                    even += 1
    return odd, even


def window_bounds():
    # Bound O/E by B for all y>3p/2, and by A for y>=15.
    for p, B, A, exceptions in (
        (2, 4, 4, ()),
        (4, F(11, 4), F(5, 2), (35, 56)),
        (8, F(7, 3), 2, (56, 59)),
    ):
        # For k=1,...,2p-1 the number of odd n differs from y*c_k
        # by at most one. Verify the linear inequality at and above 100.
        coeff = [F(1, k) - max(F(1, k), F(1, p)) / 2 for k in range(1, 2*p)]
        odd_rate, even_rate = sum(coeff[::2]), sum(coeff[1::2])
        slope = A * even_rate - odd_rate
        margin = 100 * slope - p - A * (p - 1)
        check(slope > 0 and margin > 0 and A <= B, ("large y", p))
        # Membership changes only at multiples of 1/2. Check both the
        # exact boundaries and a representative of every open interval.
        mesh = range(6*p + 1, 400)
        exceptional = []
        ratios = []
        for a in mesh:
            odd, even = mesh_counts(a, p)
            check(0 < even <= odd <= B*even, ("mesh", a, p, odd, even))
            ratios.append(F(odd, even))
            if odd > A*even:
                check(a < 60, ("sharper bound", a, p))
                exceptional.append(a)
        check(tuple(exceptional) == exceptions, ("exceptions", p, exceptional))
        print(f"p={p}: {len(mesh)} mesh points, max O/E={max(ratios)}, "
              f"rates=({odd_rate}, {even_rate}), margin at 100={margin}")


def recursion_bounds():
    # Each tuple is (upper bound for q, input lower bound for s,
    # output lower bound). The last row gives an invariant interval.
    for q, s, floor in (
        (4, F(1), F(16, 25)),
        (F(11, 4), F(16, 25), F(11, 20)),
        (F(7, 3), F(11, 20), F(1, 2)),
        (2, F(1, 2), F(1, 2)),
    ):
        value = 4*q*s / ((q + 1)*(q + s))
        check(floor <= value <= 1, ("recursion", q, s, value))
    for q, s in ((4, 1), (F(5, 2), F(16, 25)), (2, F(11, 20)), (2, F(1, 2))):
        check(q <= 4*s, ("top quotient", q, s))
    print("Recursion lower bounds: 16/25, 11/20, 1/2, 1/2.")


def bit(x, n):
    return (x // n) % 2


def period_checks():
    """Read the low bits through one complete counter cycle at each depth."""
    steps = 0
    for d in range(1, 13):
        period = 2**d
        counts = [0] * (d + 1)
        totals = [0] * d
        for k in range(1, period + 1):
            jumps = [bit(k, 2**j) - bit(k - 1, 2**j) for j in range(d)]
            change = sum(2**j * jump for j, jump in enumerate(jumps))
            check(change == (1 if k < period else 1 - period), ("carry", d, k))
            counts[jumps.count(-1)] += 1
            for j, jump in enumerate(jumps):
                totals[j] += jump
        # These multiplicities give the numerator of the period mean.
        # Each bit jump has mean zero and the constant jump has mean -1.
        coefficients = [2**(d - 1 - i) for i in range(d)] + [1]
        check(counts == coefficients, ("period classes", d, counts))
        check(totals == [0] * d, ("period sums", d, totals))
        steps += period
    print(f"Depths 1 through 12: {steps} increments, "
          "period counts and zero bit sums checked.")


def event_gram(X, T, d):
    """Difference the bits on consecutive cutoffs and append the -1 jump."""
    weights = [0] * (d + 1)
    rows = []
    resets = []
    for n in range(3, 2*X, 2):
        if n*T < X:
            continue
        for x in range(X + 1, 2*X):
            if x % n:
                continue
            k = x // n
            r = 0
            while r < d and k % 2 == 0:
                k //= 2
                r += 1
            weights[r] += 1
            jumps = [bit(x, n << j) - bit(x - 1, n << j) for j in range(d)]
            expected = [-1 if j < r else int(j == r) for j in range(d)]
            check(jumps == expected, ("jump", X, n, x, r, jumps))
            if jumps == [-1] * d:
                resets.append((n, x // n))
            rows.append(jumps + [-1])
    columns = list(zip(*rows))
    gram = [[sum(a*b for a, b in zip(u, v)) for v in columns] for u in columns]
    return tuple(weights), gram, tuple(resets)


def quotient_checks(X, T, d, expected, ratio, expected_resets=None):
    weights, gram, resets = event_gram(X, T, d)
    check(weights == expected, ("weights", X, T, d, weights))
    if expected_resets is not None:
        check(resets == expected_resets, ("reset events", X, T, d, resets))
    # Eliminate J_{d-1},...,J_1 from the raw Gram by Schur complements.
    # The two remaining axes are J_0 and the negative constant.
    r = F(weights[-1])
    pivots = []
    for j in range(d - 1, 0, -1):
        pivot = gram[j][j]
        check(pivot == weights[j] + r, ("squared length", X, j, pivot))
        check(not pivots or pivot > pivots[-1], ("order", X, j))
        pivots.append(pivot)
        keep = [i for i in range(len(gram)) if i != j]
        gram = [[gram[i][k] - F(gram[i][j]*gram[j][k], pivot)
                 for k in keep] for i in keep]
        r = 4*weights[j]*r / (weights[j] + r)
    w = weights[0]
    check(gram == [[w + r, r - w], [r - w, w + r]], ("quotient", X, gram))
    determinant = gram[0][0]*gram[1][1] - gram[0][1]**2
    check(prod(pivots)*determinant == 4**d * prod(weights), ("determinant", X))
    check(w / r == ratio, ("ratio", X, T, d, w / r))
    # A wide window guarantees the pair. A narrower one can also pass.
    if T >= 2**d or ratio <= 4:
        check(1 <= ratio <= 4, ("semistability", X, T, d))
        check(not pivots or pivots[-1]**2 < determinant, ("last block", X))
    else:
        check((4*r)**2 < determinant, ("short tail", X))
    detail = f", resets={resets}" if expected_resets is not None else ""
    print(f"X={X}, T={T}, d={d}: weights={weights}, w0/r1={ratio}{detail}")
    return weights, w / r


def refinement_check(coarse, fine):
    weights, old = coarse
    split, new = fine
    d = len(weights) - 1
    a, b = split[-2:]
    check(weights == split[:-2] + (a+b,), ("refinement", weights, split))
    gain = F(weights[0]*(a-b)**2, 4**d*a*b*(a+b))
    check(new - old == gain, ("ratio difference", d, old, new, gain))
    print(f"Depth {d} to {d+1}: split ({a}, {b}), ratio gain={gain}")


def main():
    window_bounds()
    recursion_bounds()
    period_checks()
    # X=14 is the only integer exceptional mesh location. At T>=4 the
    # least eligible odd label is either 5 or 3. At T>=8 it must be 3.
    quotient_checks(14, 4, 2, (11, 3, 1), F(11, 3))
    quotient_checks(14, 8, 2, (14, 4, 2), F(21, 8))
    quotient_checks(14, 8, 3, (14, 4, 1, 1), F(21, 8))
    quotient_checks(6, 2, 1, (4, 1), F(4))
    quotient_checks(12, 4, 2, (10, 4, 1), F(25, 8))
    quotient_checks(24, 8, 3, (25, 10, 4, 1), F(165, 64))
    quotient_checks(48, 16, 4, (58, 25, 10, 4, 1), F(6641, 3200))
    refinement_check(
        quotient_checks(23, F(23, 11), 1, (14, 6), F(7, 3)),
        quotient_checks(23, F(23, 11), 2, (14, 5, 1), F(21, 5)),
    )
    refinement_check(
        quotient_checks(25, 9, 3, (25, 10, 4, 2), F(115, 64), ((3, 16), (5, 8))),
        quotient_checks(25, 9, 4, (25, 10, 4, 1, 1), F(115, 64), ((3, 16),)),
    )
    print("All checks passed.")


if __name__ == "__main__":
    main()
