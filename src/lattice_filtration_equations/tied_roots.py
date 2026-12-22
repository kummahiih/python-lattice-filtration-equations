"""CCVI. Recover the cutoff of a divisibility graph from an exact tied root.

The input is one common root, before squaring. Complete inversion uses
the two windows of Proposition 5b. See doc/tied-roots.md for the bounds.
A very small positive reading can imply an impractically large search.
"""
from fractions import Fraction
from math import gcd, isqrt


class MissingReading(ValueError):
    """No root was supplied."""


class InadmissibleRow(ValueError):
    """The arrival or proposed cutoff is outside the experiment."""


def _arrival(n):
    if type(n) is not int or n < 3 or n % 2 == 0:
        raise InadmissibleRow("Expected an odd arrival of at least three")


def _positive(q):
    if q is None:
        raise MissingReading("No observation")
    if type(q) not in (int, Fraction):
        raise ValueError("Supply an exact int or Fraction")
    # Fraction can carry fixed-width components. Use unbounded products.
    value = Fraction(int(q.numerator), int(q.denominator))
    if value <= 0:
        raise ValueError("Expected a positive rational")
    return value


def params(n, q):
    """Return W and T. A hit in [Wt, Wt+n) has exactly Tt edges."""
    _arrival(n)
    value = _positive(q)
    a, b = value.numerator, value.denominator
    e = 2 // gcd(2, b)
    return 2*n*a*e, b*e//2


def edges(x):
    """Count undirected edges by the two strips of the hyperbola."""
    if type(x) is not int or x < 0:
        raise ValueError("Expected a nonnegative integer cutoff")
    s = isqrt(x)
    return 2*sum(x//d for d in range(1, s+1)) - s*s - x


def pair(n, x):
    """Return the unconditional roots in retained, deleted order on a live row."""
    _arrival(n)
    if type(x) is not int or x < n:
        raise InadmissibleRow("Row is not live")
    v, mass = x//n, 2*edges(x)
    return Fraction((v+1)//2, mass), Fraction(v//2, mass)


def tied(n, x):
    """Return the common exact root of a live even row."""
    u, v = pair(n, x)
    if u != v:
        raise InadmissibleRow("Unequal roots")
    return u


def accepts(n, q, x):
    """Verify one candidate without computing the inverse or a global bound."""
    _arrival(n)
    q = _positive(q)
    return (type(x) is int and x >= 2*n and (x//n) % 2 == 0
            and 4*q.numerator*edges(x) == q.denominator*(x//n))


def harmonic_cap(z, m):
    """Independent upper bound for z = T/W, given 2H_m > 1+z."""
    z = _positive(z)
    if type(m) is not int or m < 1:
        raise ValueError("Expected a positive integer index")
    twice_h = sum(Fraction(2, i) for i in range(1, m+1))
    if twice_h <= 1+z:
        raise ValueError("Harmonic index too small")
    return (m*m+2*m-twice_h)//(twice_h-1-z)


def _bracket(w, target):
    """Find consecutive squares on opposite sides, without assuming monotonicity."""
    def high(i):
        return w*edges(i*i) > target*i*i

    a, b = 1, 2
    while not high(b):
        a, b = b, 2*b
    while b-a > 1:
        mid = (a+b)//2
        if high(mid):
            b = mid
        else:
            a = mid
    return a


def _windows(n, w, target, p):
    """Intersect the strict windows in Section 4 with the prefix bound."""
    end = (p+2)**2 - 1
    if w > end:
        return []
    c = edges(w) + w - target
    if c > 0:
        k = w//c
        end = min(end, w*k + min(n-1, w-c*k))
    if end < w:
        return []
    if p < 8:
        return [(w, end)]
    d = target*(n-1)
    first_end = (2*d-1)//w
    last_start = p*p - 4*p + (-4*d)//w + 1
    if last_start <= first_end + 1:
        return [(w, end)]
    intervals = [(w, min(first_end, end)), (max(last_start, w), end)]
    return [(lo, hi) for lo, hi in intervals if lo <= hi]


def _blocks(n, w, target, lo, hi):
    """Find the first edge count at least Tt, then guard against a skipped value."""
    for k in range(max(1, (lo-n+w)//w), hi//w+1):
        a, b = max(lo, k*w), min(hi, k*w+n-1)
        while a < b:
            mid = (a+b)//2
            if edges(mid) < k*target:
                a = mid+1
            else:
                b = mid
        if edges(a) == k*target:
            yield a


def _segment(n, w, target, lo, hi):
    """Sieve tau(x)-1 in a short window by its unordered factor pairs."""
    inc = [-1]*(hi-lo+1)
    for d in range(1, isqrt(hi)+1):
        start = max(d*d, ((lo+d-1)//d)*d)
        for x in range(start, hi+1, d):
            inc[x-lo] += 1 if x == d*d else 2
    count = edges(lo-1)
    for x, change in enumerate(inc, lo):
        count += change
        k, r = divmod(x, w)
        if r < n and count == k*target:
            yield x


def recover(n, q, mode="auto"):
    """List all cutoffs in order, or [] for an inconsistent positive root.

    Choose 'blocks' for bisection, 'segment' for sieving or 'auto' for
    the complexity guarantee in Section 4. No cutoff is needed.
    """
    if mode not in ("auto", "blocks", "segment"):
        raise ValueError("Unknown search mode")
    w, target = params(n, q)
    p = _bracket(w, target)
    segment = mode == "segment" or (mode == "auto" and (n-1)*target <= p*w)
    search = _segment if segment else _blocks
    return [x for a, b in _windows(n, w, target, p)
            for x in search(n, w, target, a, b)]


def correct(n, q, received):
    """Find the unique candidate within floor((W-n)/2), or None.

    Only corrects under the size promise. A larger error can move the
    received integer into the correction interval of a different cutoff.
    """
    w, target = params(n, q)
    if type(received) is not int:
        raise ValueError("Expected an integer cutoff")
    radius = (w-n)//2
    lo, hi = max(w, received-radius), received+radius
    return next(_blocks(n, w, target, lo, hi), None)


def interval(n, low, high, left=True, right=False):
    """List a positive interval's inverse lazily. Include [low, high) by default."""
    _arrival(n)
    low, high = _positive(low), _positive(high)
    if low > high or type(left) is not bool or type(right) is not bool:
        raise ValueError("Expected ordered endpoints and boolean inclusion flags")
    if low == high:
        if left and right:
            yield from recover(n, low)
        return
    p = _bracket(*params(n, low))
    for x in range(2*n, (p+2)**2):
        if (x//n) % 2 == 0:
            q = tied(n, x)
            if (low < q or left and low == q) and (q < high or right and q == high):
                yield x


def queries(n, xs, ties_only=False):
    """Yield (worst class size, arrival) for each feasible extra row.

    Require distinct candidates in one primary fiber. On it E(x) is
    proportional to the primary row length, so ratios suffice to score ties.
    """
    xs = tuple(xs)
    if type(ties_only) is not bool:
        raise ValueError("Expected a boolean tie policy")
    if not xs or len({tied(n, x) for x in xs}) != 1 or len(set(xs)) != len(xs):
        raise ValueError("Expected distinct cutoffs from one nonempty fiber")
    for j in range(3, min(xs)+1, 2):
        if j == n:
            continue
        cells = {}
        for x in xs:
            u = x//j
            if u % 2:
                if ties_only:
                    break
                key = ("gap", x)  # The reciprocal gap fixes the mass.
            else:
                key = Fraction(u, x//n)
            cells[key] = cells.get(key, 0)+1
        else:
            yield max(cells.values()), j


def best(n, xs, ties_only=False):
    """Minimize the largest class, then the index. Return None if infeasible."""
    return min(queries(n, xs, ties_only), default=None)
