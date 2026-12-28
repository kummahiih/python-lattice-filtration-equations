"""CCXXII. Candidate grids for aligned readings and short follow-up rows.

The finite bounds use the published inequalities in doc/short-separators.md.
All computations, including construction of the search intervals, are exact.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

from .cutoff_recovery import PairEquation, root_tests
from .tied_roots import edges, tied


def _error(limit, width):
    """Integer upper bound for the error at any block start through limit."""
    bits = limit.bit_length()
    # Ceiling cube root, avoiding a floating conversion on large integers.
    low, high = 0, 1 << ((bits+2)//3)
    while high-low > 1:
        mid = (low+high)//2
        if mid**3 < limit:
            low = mid
        else:
            high = mid
    # Berkane, Bordellès and Ramaré, Theorems 1.1 and 1.2.
    # Below each threshold fall back to sqrt(n).
    cap = min(isqrt(limit)+1, max(75, 2*(isqrt(limit)+1)//5 + 1),
              max(100, (54*high*bits+99)//100))
    return cap + (width-1)*(bits+1)


def _center(k, c):
    """Integer within two of k*exp(c) on [0,1], via a lower Taylor sum."""
    c = max(0, min(1, c))
    term = total = Fraction(k)
    for i in range(1, k.bit_length()+2):
        term = term*c/i
        total += term
    return total//1


def grid_intervals(period, width, limit, *, max_denominator=None):
    """Yield (ratio, range of indices) candidates for repeats of E(period*k+r)/k.

    Positive k, 0 <= r < width and both cutoffs <= limit. A denominator
    cap restricts the claim to ratios at or below that reduced denominator.
    A candidate need not have any actual hit. No range of remainders is
    excluded by the choice of remainder at the other end.
    """
    if (any(type(x) is not int for x in (period, width, limit))
            or not 1 <= width <= period or period < 2 or limit < 1):
        raise ValueError("Require period >= 2, 1 <= width <= period and limit >= 1")
    if max_denominator is not None and (type(max_denominator) is not int
                                        or max_denominator < 1):
        raise ValueError("Use a positive integer denominator cap")
    last = limit//period
    error = _error(limit, width)
    cap = 3*error//period
    if max_denominator is not None:
        cap = min(cap, max_denominator)
    first = 1
    while first <= last:
        stop = min(2*first-1, last)
        base = period*first
        # Small blocks can be cheaper to visit directly than by slope.
        if first <= cap:
            for k in range(first, stop+1):
                for n in range(period*k, min(period*k+width, limit+1)):
                    q = Fraction(edges(n), k)
                    if q.denominator <= cap:
                        yield q, range(k, k+1, q.denominator)
            first *= 2
            continue
        error = _error(min(limit, 2*base+width-1), width)
        anchor = edges(base)
        # Compare with log(k/first) in [0,1]. Leave room for both errors.
        radius = 2 + 6*error//period
        for d in range(1, min(cap, stop)+1):
            low = max(1, -((2*error-anchor)*d//first))
            high = (anchor+base+2*error)*d//first
            for p in range(low, high+1):
                if gcd(p, d) != 1:
                    continue
                c = Fraction(p*first-anchor*d, base*d)
                mid = _center(first, c)
                start = max(first, mid-radius)
                end = min(stop, mid+radius)
                indices = range(start+(-start)%d, end+1, d)
                if indices:
                    yield Fraction(p, d), indices
        first *= 2


def grid_blocks(period, width, limit, *, max_denominator=None):
    """Expand the arithmetic progressions from grid_intervals one block at a time."""
    for q, indices in grid_intervals(period, width, limit, max_denominator=max_denominator):
        for k in indices:
            yield q, k


def grid_collisions(period, width, limit, *, max_denominator=None):
    """All pairs in the specified grid search, grouped by the exact ratio."""
    hits = defaultdict(list)
    for ratio, k in grid_blocks(period, width, limit, max_denominator=max_denominator):
        target = ratio.numerator*(k//ratio.denominator)
        start = period*k
        for n in range(start, min(start+width, limit+1)):
            if (isqrt(n)-n-target) % 2:
                continue
            if edges(n) == target:
                hits[ratio].append(n)
                break  # E is strictly increasing on this block.
    return {q: tuple(combinations(sorted(xs), 2)) for q, xs in hits.items() if len(xs) > 1}


def short_row(x):
    """Guaranteed tied query given the least candidate of a tied row-3 fiber."""
    if type(x) is not int or x < 9 or x//3 % 2:
        raise ValueError("Supply a row-three tie from cutoff nine")
    h = max(1, isqrt(x)//16)
    j = x//(2*h) if x >= 1024 else 3*(x//6)
    return j - (j+1)%2


def interval_rows(candidates):
    """Give unrestricted and constant-tie separators for a row-3 fiber.

    The constant-tie search minimizes the row among those with one
    common positive even count on the entire interval, not over all ties.
    """
    xs = sorted(candidates)
    if (len(xs) < 2 or len(set(xs)) != len(xs)
            or any(type(x) is not int or x < 9 for x in xs)
            or len({tied(3, x) for x in xs}) != 1):
        raise ValueError("Supply distinct candidates with the same row-three tie")
    x, y = xs[0], xs[-1]
    free = max(5, (y-x) | 1)
    # The short query is a proved upper bound for this loop.
    for j in range(free, short_row(x)+1, 2):
        if x//j == y//j and x//j % 2 == 0:
            return free, j
    raise AssertionError("Missing guaranteed constant count")


def main():
    xs = (174097, 174151)
    free, fixed = interval_rows(xs)
    rows = (3, 9, free, fixed, short_row(min(xs)))
    equation = PairEquation(combinations(xs, 2), root_tests(rows))
    print("Pairs separated:", equation.scores())
    print("Repeated ratios:", grid_collisions(18, 3, 174151, max_denominator=1))


if __name__ == "__main__":
    main()
