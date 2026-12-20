"""Finite checks for optional occupancy. Python 3.10+, standard library.

Run python -I -S -B check_optional.py from the extracted directory.
The combinatorial check uses the necessity proof from the paper. The moment
check clears the Vandermonde denominator before doing integer arithmetic.
No floating-point comparison or external package is used.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def label(x):
    if x % 6 == 3:
        return 0
    return 1 if x % 30 in (5, 25) else None


def alternating_size(L, A):
    """Longest even cyclic alternating selection with spacings >= 2A+1.

    By translation through periods a chosen V site can start at 5 or 25.
    For each start keep prefix optima for paths ending in U and V.
    The closing edge must also respect the separation.
    """
    n, gap = 30*L, 2*A+1
    best = 0
    for start in (5, 25):
        pref = [[0, 1]]
        for x in range(1, n-gap+1):
            row = pref[-1].copy()
            site = label(start+x)
            if site is not None and x >= gap:
                prior = pref[x-gap][1-site]
                if prior:
                    row[site] = max(row[site], prior+1)
            pref.append(row)
        best = max(best, pref[-1][0])
    return best


def remainder(poly, divisor):
    """Integer polynomial remainder for a monic divisor, low degree first."""
    assert divisor[-1] == 1
    r = list(poly)
    for k in range(len(r)-len(divisor), -1, -1):
        a = r[k+len(divisor)-1]
        if a:
            for j, b in enumerate(divisor):
                r[k+j] -= a*b
    return r[:len(divisor)-1]


@lru_cache(None)
def cyclotomic(n):
    """Compute Phi_n by exact division of x^n - 1 by the earlier factors."""
    p = [-1] + [0]*(n-1) + [1]
    for k in range(1, n):
        if n % k:
            continue
        div = cyclotomic(k)
        q = [0]*(len(p)-len(div)+1)
        for t in range(len(q)-1, -1, -1):
            q[t] = p[t+len(div)-1]
            for j,c in enumerate(div):
                p[t+j] -= q[t]*c
        require(not any(p), ('division', n, k))
        p = q
    return tuple(p)


@lru_cache(None)
def reduction(n):
    """Certify a homomorphism Z[zeta_n] -> F_p, zeta_n -> root."""
    p, root = {60: (61, 2), 150: (151, 6), 240: (241, 7), 330: (331, 3),
               420: (421, 2), 510: (1021, 15), 600: (601, 7)}[n]
    require(p > 1 and all(p % i for i in range(2, isqrt(p)+1)), ('prime', p))
    powers = tuple(pow(root, k, p) for k in range(n))
    require(pow(root, n, p) == 1 and len(set(powers)) == n, ('order', n))
    value = sum(a*powers[k] for k, a in enumerate(cyclotomic(n)))
    require(value % p == 0, ('cyclotomic image', n))
    return p, powers


def certify_columns(n, sites, frequencies):
    """Prove that (zeta_n^(d*x)) with rows d, columns x has full column rank.

    A nonzero maximal minor after reduction is nonzero over the complex
    numbers. Only roots of unity are reduced, never unknown amplitudes.
    """
    p, powers = reduction(n)
    rows = [[powers[(d*x) % n] for x in sites] for d in frequencies]
    for k in range(len(sites)):
        pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
        require(pivot is not None, ('rank', n, sites, frequencies, k))
        rows[k], rows[pivot] = rows[pivot], rows[k]
        inv = pow(rows[k][k], -1, p)
        for i in range(k+1, len(rows)):
            a = rows[i][k]*inv % p
            rows[i] = [(x-a*y) % p for x, y in zip(rows[i], rows[k])]


def short_gaps():
    """Enumerate local alternatives assuming both words' gaps are < 60.

    Opposite sites must be > 2A apart. Two V sites 10 apart are forbidden
    by the unique lag-10 product and Fourier inversion when L < 2w.
    The step from zero moments to the gap bound is analytic.
    """
    require([(r, (r+10) % 30) for r in range(30)
             if label(r) == label(r+10) == 1] == [(25, 5)], 'V lag 10')
    require(not any(label(r) == label(r+10) == 0 for r in range(30)), 'U lag 10')
    for A in (7, 8, 9):
        marked = set()
        for x in range(30):
            if label(x) is None:
                continue
            for gap in range(1, 60):
                y = x+gap
                if label(y) != label(x):
                    continue
                inside = [z for z in range(x+2*A+1, y-2*A)
                          if label(z) == 1-label(x)]
                if label(x) == 0:
                    # Two V sites between consecutive U sites would need
                    # a pair with a difference other than 10.
                    require(all(t-s == 10 for s, t in combinations(inside, 2)),
                            ('two V in U gap', A, x, y))
                elif inside:
                    marked.add((x, y % 30, gap))
        require(marked == {(5, 25, 50), (25, 5, 40)}, ('V gaps', A, marked))
        # A closed chain alternates the two arcs, so N = 90r. At d = r
        # the two phases are not antipodal and no positive masses cancel.
        for B in range(7):
            w = 2*B+1
            for L in range(3, 2*w, 3):
                n, d = 30*L, L//3
                require(1 <= d < w and all((d*g) % n != n//2 for _, _, g in marked),
                        ('phase obstruction', A, B, L))


def five_periods(A):
    """Independent obstruction at N=150, B=1 without a quadrature gap bound.

    Enumerate every pair passing cross separation, the V lag-10 exclusion
    and six cyclic changes of word. These are necessary tests only.
    For every surviving V support, its four nonzero moment equations
    have trivial kernel even over C. This rules out orthogonal Weyl images.
    """
    n = 150
    v_pool = [x for x in range(n) if label(x) == 1]
    u_pool = [x for x in range(n) if label(x) == 0]
    pairs = supports = 0
    for size in range(3, len(v_pool)+1):
        for v in combinations(v_pool, size):
            if any((x+10) % n in v for x in v):
                continue
            allowed = [x for x in u_pool if all(2*A < (x-y) % n < n-2*A for y in v)]
            count = 0
            for m in range(3, len(allowed)+1):
                for u in combinations(allowed, m):
                    colors = [label(x) for x in sorted(u+v)]
                    if sum(c != colors[j-1] for j, c in enumerate(colors)) >= 6:
                        count += 1
            if count:
                certify_columns(n, v, (-2, -1, 1, 2))
                pairs += count
                supports += 1
    require((pairs, supports) == (4725 if A == 7 else 465, 15),
            ('candidate counts', A, pairs, supports))
    print(f'A={A}, B=1, L=5: {pairs} candidate pairs, {supports} V supports, '
          'zero orthogonal candidates.')


def clearing_test(n, positions, expect_overlap):
    """Check all signed moments after clearing the common denominator.

    The j-th coefficient, up to a common factor, is (-1)^j times
    z_j^(w-1) times the Vandermonde product excluding j. Check every
    resulting sum exactly in Z[x]/(x^n-1), with z_j=x^positions[j].
    Distinct positions imply the denominator at a primitive root is nonzero.
    The alternating signs of the actual real weights follow from the
    half-angle identity in the proof.
    """
    m = len(positions)
    minors = []
    for omit in range(m):
        v = [1] + [0]*(n-1)
        for j in range(m):
            if j == omit:
                continue
            for k in range(j+1, m):
                if k == omit:
                    continue
                a,b = positions[j],positions[k]
                v = [p-q for p,q in zip(v[-b:]+v[:-b], v[-a:]+v[:-a])]
        require(any(v), ('minor', n, omit))
        minors.append(v)
    nonzero = []
    for power in range(m-1):
        col = [0]*n
        v_part = [0]*n
        for j,(p,minor) in enumerate(zip(positions,minors)):
            s = (power*p) % n
            sign = (-1)**j
            for i,c in enumerate(minor):
                col[(i+s) % n] += sign*c
                if j % 2 == 0:
                    v_part[(i+s) % n] += sign*c
        require(not any(col), ('moment', n, power))
        d = power - (m//2-1)
        if d >= 0 and any(remainder(v_part, cyclotomic(n))):
            nonzero.append(d)
    require(0 in nonzero, ('norm', n))
    # Even-indexed sites are the V word. A nonzero remainder there
    # proves a nonzero phase overlap at a primitive n-th root.
    require((len(nonzero)>1) == expect_overlap, ('overlap', n, nonzero))


def separated(B, mid):
    w = 2*B+1
    L = 3*B+2 if mid else w
    n = 30*L
    if mid:
        x = 5
        pos = []
        for g,delta in [(50,22),(40,20)]*B + [(60,28)]:
            pos.extend((x, x+delta))
            x += g
        require(x == n+5, ('closing', B))
    else:
        pos = [30*t+r for t in range(w) for r in (5,21)]
    gaps = [b-a for a,b in zip(pos,pos[1:]+[pos[0]+n])]
    require(min(pos)>=0 and max(pos)<n and len(pos)==2*w, ('sites', B))
    require([label(x) for x in pos]==[1,0]*w, ('color', B))
    require(min(gaps)>2*(9 if mid else 6), ('gap', B))
    clearing_test(n, pos, mid and B>0)
    if mid:
        # For a fixed position shift the phase images have this square
        # Fourier matrix up to transpose and invertible amplitude scaling.
        # The checked gaps make the supports for distinct shifts disjoint.
        for sites in (pos[::2], pos[1::2]):
            certify_columns(n, sites, range(-B, B+1))


def optional_overlap(B):
    """The two families of irregular polygons in the classification."""
    w = 2*B+1
    x = 5
    low = []
    for gap, offset in [(20, 10), (40, 20)] + [(30, 16)]*(w-2):
        low.extend((x, x+offset))
        x += gap
    wide = [s for t in range(w) for s in (60*t+5, 60*t+(33 if t else 39))]
    for n, pos, radius in ((30*w, low, 4), (60*w, wide, 12)):
        require(len(pos) == 2*w and [label(x) for x in pos] == [1, 0]*w,
                ('irregular labels', B, radius))
        require(all(y-x > 2*radius for x, y in zip(pos, pos[1:]+[n+pos[0]])),
                ('irregular spacing', B, radius))
        clearing_test(n, pos, True)


def high(B):
    """Directly check all off-origin overlaps of the two single residues.

    A full rotation orbit of n-th roots has sum zero if its length > 1.
    This checks the geometric series via orbit counting, not a phase tolerance.
    """
    L = 2*(2*B+1)
    n = 30*L
    words = [{30*t+3:0 for t in range(L)}, {30*t+5:(n//2)*(t%2) for t in range(L)}]
    for f in words:
        for g in words:
            for h in range(-28,29):
                for d in range(-2*B,2*B+1):
                    exps = [(e-g[(x+h)%n]+d*x)%n for x,e in f.items() if (x+h)%n in g]
                    if f is g and h==d==0:
                        require(exps==[0]*L, 'norm')
                    elif exps:
                        step = (exps[1]-exps[0])%n
                        size = n // gcd(step,n)
                        require(size>1 and len(exps)%size==0 and all(
                            x==(exps[0]+step*i)%n for i,x in enumerate(exps)), ('orbit', B,h,d))


def main():
    short_gaps()
    print('A=7,8,9: if both words have gaps below 60, V gaps must alternate 40 and 50.')
    for A in (7, 8, 9):
        five_periods(A)
    cases = 0
    for B in range(7):
        w = 2*B+1
        for h in range(-28,29):
            require(sum(label(i)==0 and label(i+h)==1 for i in range(30))<=1, ('unique',h))
        for A in range(1,15):
            predicted = w if A<=6 else 3*B+2 if A<=9 else 2*w
            for L in range(1,2*w):
                require((alternating_size(L,A)>=2*w)==(L>=predicted), ('packing',A,B,L))
                cases += 1
        separated(B, False)
        separated(B, True)
        high(B)
        if 1 <= B <= 4:
            optional_overlap(B)
        print(f'B={B}: minima {w}, {3*B+2}, {2*w}. Constructions passed.')
    print('Both irregular placements give nonzero overlaps at B=1..4.')
    print('Full column rank certified for both middle-range phase blocks at B=0..6.')
    print(f'Passed {cases} alternating-packing tests. General bounds are proved in the paper.')


if __name__ == '__main__':
    main()
