"""Finite exact checks for quantum codes on least-prime-factor supports.

Python 3.10 or later, standard library only. Run directly with Python and the flags -I -S -B.
A term (e, c) denotes c times the e-th power of the ambient primitive root.
All coefficients are integers. Words are unnormalized and indexed by site.
"""

from functools import cache
from itertools import product
from math import gcd, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


@cache
def factors(n):
    """Pairs (prime, largest power of this prime dividing n)."""
    check(type(n) is int and n >= 1, "invalid root order")
    result = []
    p = 2
    while p*p <= n:
        power = 1
        while n % p == 0:
            power *= p
            n //= p
        if power > 1:
            result.append((p, power))
        p += 1
    if n > 1:
        result.append((n, n))
    return tuple(result)


def add(v, i, c):
    v[i] = v.get(i, 0) + c
    if v[i] == 0:
        del v[i]


def reduce_root(n, terms):
    """Exact coordinates in a rational basis of the cyclotomic field.

    For each p | n eliminate exponents whose highest base-p digit modulo
    p^v_p(n) is p-1. The p powers with exponents e + i*n/p sum to zero.
    They run through all values of this digit and preserve the coordinates
    at every other prime. The remaining phi(n) powers span, hence form a
    basis since the field degree is phi(n). This includes n=1.
    """
    primes = factors(n)
    v = {}
    for e, c in terms:
        add(v, e % n, c)
    for p, power in primes:
        stop = power - power//p
        for e in [x for x in v if x % power >= stop]:
            c = v.pop(e)
            for i in range(1, p):
                add(v, (e + i*(n//p)) % n, -c)
    return v


ONE = ((0, 1),)


def constant(sites):
    return dict.fromkeys(sites, ONE)


def primes_through(q):
    ps = tuple(k for k in range(2, q+1) if factors(k) == ((k, k),))
    check(q >= 5 and ps[-1] == q, "second label must be prime and at least 5")
    return ps


def sample(q, periods, kind):
    """Build the paper's examples. 'positive' is a deliberate bad control."""
    s = prod(primes_through(q)[:-1])
    n = q*s*periods
    check(type(periods) is int and periods >= 1, "invalid period count")
    u = constant(range(3, n, 6))
    v = constant(q*k for k in range(s*periods) if gcd(k, s) == 1)
    if kind == "positive":
        return n, (u, v)
    if q == 5 and kind in ("frequency", "radius", "chirp"):
        for x in v:
            v[x] = ((3*(n//periods)*(x//30), 1),)
        if kind != "frequency":
            check(periods == 6, "six-period example")
            for x in u:
                j = (x % 30 - 3)//6
                if kind == "radius":
                    u[x] = ((0, -3 if j == 0 else 2),)
                else:
                    u[x] = ((36*j*j, 1),)
    elif q == 7 and periods == 2 and kind == "golden":
        for x in v:
            j = (x % 210) % 42
            row = 7 if j == 7 else 77
            k, r = divmod(x % 210 - row, 42)
            check(r == 0 and k in range(4), "golden row")
            sign = 1 if x < 210 else -1
            # tau = zeta_5 + zeta_5^(-1).
            v[x] = ((0, sign),) if k in (0, 3) else ((84, -sign), (-84, -sign))
    elif q >= 11 and periods == 1 and kind == "sines":
        for x in v:
            a = (x//q * pow(s//5, -1, 5)) % 5
            b = (x//q * pow(s//7, -1, 7)) % 7
            # Each sine times 2i is a difference of powers. The common
            # factor -4 on the whole word has no effect after normalization.
            v[x] = tuple((i*a*(n//5) + j*3*b*(n//7), i*j)
                         for i, j in product((-1, 1), repeat=2))
    elif q >= 7 and kind == "signs":
        for x in v:
            v[x] = ((0, 1 if (x//q) % 5 in (1, 2) else -1),)
    else:
        raise ValueError("unknown example")
    return n, (u, v)


def check_supports(n, words, q):
    """Compare every site with direct, ordered marking by divisibility."""
    ps = primes_through(q)
    marked = {p: set() for p in (3, q)}
    for x in range(n):
        for p in ps:
            if x % p == 0:
                if p in marked:
                    marked[p].add(x)
                break
    for p, w in zip((3, q), words, strict=True):
        check(set(w) == marked[p], ("support", n, p))


def overlap(n, u, v, h, d):
    return reduce_root(n, (
        (a - b + d*x, c*f)
        for x, left in u.items()
        for b, f in v.get((x+h) % n, ())
        for a, c in left
    ))


def failures(n, words, radius=1, phase=1):
    """Nonzero off-diagonal entries up to scalar phases and multiplicity.

    The two origin self terms are positive by the occupancy check. Every
    other comparison of error images reduces to one of these differences.
    """
    check(len(words) == 2, "two words required")
    for w in words:
        check(w and all(type(x) is int and 0 <= x < n for x in w), "site range")
        for a in set(w.values()):
            check(all(type(e) is type(c) is int for e, c in a), "integer terms")
            check(reduce_root(n, a), "unoccupied site")
    return {(i, j, h, d)
            for i, j in product(range(2), repeat=2)
            for h in range(-2*radius, 2*radius+1)
            for d in range(-2*phase, 2*phase+1)
            if (i != j or h or d) and overlap(n, words[i], words[j], h, d)}


def rank(columns):
    """Sparse rational rank by integer column elimination with exact pivots."""
    pivots = {}
    for column in columns:
        v = column.copy()
        while v:
            i = min(v)
            if i not in pivots:
                pivots[i] = v
                break
            u = pivots[i]
            a, b = u[i], v[i]
            v = {k: a*c for k, c in v.items()}
            for k, c in u.items():
                add(v, k, -b*c)
            if v:
                divisor = gcd(*v.values())
                if divisor > 1:
                    v = {k: c//divisor for k, c in v.items()}
    return len(pivots)


def equations(n, sites):
    # Negative frequencies are conjugates for the integer lattice.
    return [{(d, e): c for d in range(3)
             for e, c in reduce_root(n, [(d*x, 1)]).items()} for x in sites]


def combine(columns, coefficients):
    total = {}
    for column, a in zip(columns, coefficients, strict=True):
        for i, c in column.items():
            add(total, i, a*c)
    return total


def crossing_lattice(q):
    """Compute each rational nullity from the actual +2 crossings."""
    s = prod(primes_through(q)[:-1])
    n = q*s
    _, (u, v) = sample(q, 1, "positive")
    sources = [x for x in u if (x+2) % n in v]
    m = len(sources)
    check(m == prod(p-1 for p, _ in factors(s//6)), "crossing count")
    check(sum((x-2) % n in v for x in u) == m, "reverse count")
    nullities = []
    for copies in (1, 2, 3):
        sites = [x + t*n for t in range(copies) for x in sources]
        # Removing the common offset leaves exponents divisible by 6q.
        check(all((x-sites[0]) % (6*q) == 0 for x in sites), "crossing step")
        cols = equations(copies*(s//6), [(x-sites[0])//(6*q) for x in sites])
        nullities.append(len(cols) - rank(cols))
    check(nullities == [0, 0, m-1], "crossing nullities")
    # At three copies check that each repeated consecutive difference is
    # in the kernel. These vectors generate all repeated zero-sum rows.
    sums = [combine(cols[i::m], (1, 1, 1)) for i in range(m)]
    check(all(a == b for a, b in zip(sums, sums[1:])), "difference basis")
    basis = [{i+t*m: 1 for t in range(3)} | {i+1+t*m: -1 for t in range(3)}
             for i in range(m-1)]
    for i, a in enumerate(basis):
        for j, b in enumerate(basis):
            dot = sum(c*b.get(k, 0) for k, c in a.items())
            check(dot == {0: 6, 1: -3}.get(abs(i-j), 0), "Gram entry")
    previous, det = 0, 1
    for _ in basis:
        previous, det = det, 6*det - 9*previous
    check(det == m*3**(m-1), "Gram determinant")
    row = [1 if ((x+2)//q) % 5 in (1, 2) else -1 for x in sources]
    check(not combine(cols, row*3) and sum(row) == 0, "balanced signs")
    check(sum(c*c for c in row*3) == 3*m, "full-support length")
    return m, nullities, det


def decoder(periods):
    lookup = {}
    for j, row in enumerate(((3, 9, 15, 21, 27), (5, 25))):
        for r, a, b in product(row, range(-1, 2), range(-1, 2)):
            key = ((3*j+b) % periods, r+a)
            check(key not in lookup, "syndrome collision")
            lookup[key] = (a, b)
    check(len(lookup) == 63 and len(set(lookup.values())) == 9, "lookup sizes")
    check((lookup[0, 4], lookup[3, 4]) == ((1, 0), (-1, 0)), "two arrivals")
    return lookup


def six_periods():
    ranks = [rank(equations(n, range(n))) for n in range(1, 7)]
    check(ranks == [1, 2, 3, 4, 5, 5], "six ranks")
    g = [1, -1]*3
    check(not combine(equations(6, range(6)), g) and sum(c*c for c in g) == 6,
          "alternating generator")
    for periods in (6, 7, 11):
        n, words = sample(5, periods, "frequency")
        check_supports(n, words, 5)
        check(not failures(n, words), ("block frequency", n))
        decoder(periods)
    print("q=5   ranks", ranks, "  decoder and Gram checks at L=6,7,11")


def three_bands(phase):
    w = 2*phase+1
    periods = 3*w
    n, (u, v) = sample(5, periods, "positive")
    for x in u:
        j = (x % 30 - 3)//6
        u[x] = (((n//5)*j*j, 1),)
    for x in v:
        t, r = divmod(x, 30)
        frequency = w if r == 5 else 2*w
        v[x] = (((n//periods)*frequency*t, 1),)
    return n, (u, v)


def radius_checks():
    for kind in ("radius", "chirp"):
        n, words = sample(5, 6, kind)
        check_supports(n, words, 5)
        check(not failures(n, words, 4), ("position radius four", kind))
        u, v = words
        check(not overlap(n, u, u, 10, 0) and overlap(n, v, v, 10, 0),
              "radius-five obstruction in example")
    for row in product((-2, -1, 1, 2), repeat=5):
        if sum(x*x for x in row) < 11:
            check(sum(x*row[(j+1) % 5] for j, x in enumerate(row)), "integer lower bound")
    small = (1, 1, -1, -2, 2)
    u = {x: ((0, small[(x % 30 - 3)//6]),) for x in u}
    check(sum(x*x for x in small) == 11 and not failures(n, (u, v), 4), "row minimum")
    for h, first, second in ((2, 3, 5), (-8, 3, -5), (10, -5, 5)):
        left = v if h == 10 else u
        pairs = {(x, (x+h) % n) for x in left if (x+h) % n in v}
        check(pairs == {((first+30*t) % n, (second+30*t) % n)
                        for t in range(6)}, ("forced pairs", h))
    print("q=5   N=180  radius 4, integer and chirp weights, 54 images each")
    for b in (0, 1, 2):
        n, words = three_bands(b)
        check_supports(n, words, 5)
        check(not failures(n, words, 14, b), ("three bands", b))
        u, v = words
        # The normalized shift-by-30 diagonals are 1 and -1/2.
        check(overlap(n, u, u, 30, 0) == {0: len(u)}, "first period correlation")
        check(overlap(n, v, v, 30, 0) == {0: -(len(v)//2)}, "second period correlation")
        # A nonflat optimizer, a frequency swap and a common phase shift.
        u = {x: ((x+e, c),) for x, ((e, c),) in u.items()}
        v = {x: ((x-e, c if x % 30 == 5 else 2*c),)
             for x, ((e, c),) in v.items()}
        check(not failures(n, (u, v), 14, b), "modulated nonflat example")
        print(f"q=5   N={n}  radii (14,{b}), {4*57*(4*b+1)-2} zero moments")
    for a in (1, 4):
        step = 2*a + 1
        n = 6*step
        words = tuple(constant(range(j*step, n, 2*step)) for j in (0, 1))
        check(not failures(n, words, a), ("finite GKP comparison", a))
    print("GKP controls   N=18,54  radii 1,4")


def negative_controls():
    n, (u, v) = sample(5, 6, "positive")
    bad = failures(n, (u, v))
    check((0, 1, 2, 0) in bad and len(bad) == 4, "positive amplitudes")
    check(sum((3-abs(h))*(3-abs(d)) for _, _, h, d in bad) == 12,
          "positive Gram mismatch count")
    for q, periods, kind, site in ((5, 6, "frequency", 35),
                                    (7, 2, "golden", 77),
                                    (11, 1, "sines", 11)):
        n, (u, v) = sample(q, periods, kind)
        v[site] = tuple((e, -c) for e, c in v[site])
        check((0, 1, 2, 0) in failures(n, (u, v)), ("sign flip", q))
    for q, copies in product((7, 11, 13), (1, 2)):
        n, (u, v) = sample(q, copies, "signs")
        check(not overlap(n, u, u, 0, copies), "flat first word")
        expected = copies*(-1)**len(factors(n//(q*copies)))
        check(overlap(n, v, v, 0, copies) == {0: expected}, "flat second word")
    print("Negative controls   positive words, sign flips and short flat codes rejected")


def main():
    six_periods()
    for q, count, kind in ((7, 2, "golden"), (11, 1, "sines"), (13, 1, "sines")):
        m, nullities, det = crossing_lattice(q)
        dims = []
        for copies, mode in ((count, kind), (3, "signs")):
            n, words = sample(q, copies, mode)
            check_supports(n, words, q)
            check(not failures(n, words), ("Gram check", q, copies, mode))
            dims.append(n)
        print(f"q={q:<2}  {kind} and signs N={dims}  m={m}  nullities={nullities}"
              f"  det={det if q == 7 else f'{m}*3^{m-1}'}")
    radius_checks()
    negative_controls()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
