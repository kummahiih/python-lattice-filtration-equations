"""CLXXXV. Verify the sieve census using only the Python 3.10+ standard library.

The certificate is a table of graphs, proposed rectangle covers and exact
return fractions. None of the repository's graph or solver code is imported.
"""
import json
from collections import Counter, defaultdict
from csv import DictReader
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so that all exact checks are enabled.")

V = tuple(range(1, 13))
D = (0, 11, 6, 4, 4, 2, 4, 1, 3, 2, 3, 1, 5)  # entry zero unused
SCALE = lcm(*D[1:])
assert SCALE == 660
STAR = frozenset((1, i) for i in V if i > 1)
ORIGINAL = frozenset((i, j) for i, j in combinations(V, 2) if j % i == 0)
LOW = (ORIGINAL - {(3, 12), (5, 10)}) | {(3, 5), (10, 12)}
HIGH = (ORIGINAL - {(2, 4), (3, 9)}) | {(2, 3), (4, 9)}
U = tuple(i for i in V if 1 < i and 1 < D[i])
assert U == (2, 3, 4, 5, 6, 8, 9, 10, 12)


def arrows(g):
    return frozenset(g) | frozenset((j, i) for i, j in g)


def validate(g):
    assert len(g) == 23 and all(type(i) is type(j) is int and 1 <= i < j <= 12 for i, j in g)
    d = Counter(i for e in g for i in e)
    assert tuple(d[i] for i in V) == D[1:]
    assert STAR <= g and all(i in U and j in U for i, j in g - STAR)


def coefficient_count():
    """Independent coefficient extraction by edge, with no graph generation."""
    pairs = tuple(combinations(range(len(U)), 2))
    possible = []
    for k in range(len(pairs)+1):
        cap = Counter(i for pair in pairs[k:] for i in pair)
        possible.append(tuple(cap[i] for i in range(len(U))))

    @lru_cache(None)
    def coeff(k, wanted):
        if any(u < 0 or u > v for u, v in zip(wanted, possible[k])):
            return 0
        if k == len(pairs):
            return 1
        i, j = pairs[k]
        down = list(wanted)
        down[i] -= 1
        down[j] -= 1
        return coeff(k+1, wanted) + coeff(k+1, tuple(down))

    return coeff(0, tuple(D[i]-1 for i in U))


def group_on_core():
    """1, 2 and 12 are fixed. Swapping the two leaves has trivial action."""
    cells = tuple(tuple(i for i in U if D[i] == d) for d in sorted({D[i] for i in U}))
    for images in product(*(permutations(c) for c in cells)):
        p = dict(zip(V, V))
        for c, t in zip(cells, images):
            p.update(zip(c, t))
        yield p


GROUP = tuple(group_on_core())
assert len(GROUP) == 24


def orbit(core):
    return {frozenset((min(p[i], p[j]), max(p[i], p[j])) for i, j in core)
            for p in GROUP}


def moments(g):
    """Uniform-start return probabilities by exact integer path counting."""
    neighbors = {i: [] for i in V}
    for i, j in g:
        neighbors[i].append(j)
        neighbors[j].append(i)
    traces = [0]*6
    for start in V:
        col = [int(i == start) for i in range(13)]
        for t in range(1, 6):
            col = [0] + [(SCALE//D[i])*sum(col[j] for j in neighbors[i]) for i in V]
            traces[t] += col[start]
    return tuple(Fraction(traces[t], 12*SCALE**t) for t in range(1, 6))


def triangle_return(g):
    """Six rooted orientations per triangle, each with a 1/12 starting factor."""
    return sum((Fraction(1, 2*D[i]*D[j]*D[k])
                for i, j, k in combinations(V, 3)
                if {(i, j), (j, k), (i, k)} <= g), Fraction(0))


def colorable(arcs, limit):
    """Can the incompatibility graph be colored with at most limit colors?

    Two arrows conflict if a common rectangle needs a missing corner.
    Pairwise compatibility suffices because every required corner comes
    from some pair. Thus color classes and rectangle covers are equivalent.
    The recursion breaks color symmetry by introducing new colors in order.
    """
    pairs = tuple(sorted(arcs))
    conflicts = [sum(1 << j for j, (x, y) in enumerate(pairs)
                     if (u, y) not in arcs or (x, v) not in arcs)
                 for u, v in pairs]
    sizes = [c.bit_count() for c in conflicts]

    def visit(remaining, forbidden, used):
        if not remaining:
            return True
        i = max(remaining, key=lambda j: (forbidden[j].bit_count(), sizes[j], j))
        rest = remaining - {i}
        choices = ((1 << min(used+1, limit))-1) & ~forbidden[i]
        while choices:
            bit = choices & -choices
            choices ^= bit
            nxt = forbidden.copy()
            for j in rest:
                if conflicts[i] & (1 << j):
                    nxt[j] |= bit
            if visit(rest, nxt, max(used, bit.bit_length())):
                return True
        return False

    return visit(set(range(len(pairs))), [0]*len(pairs), 0)


def check_cover(g, boxes):
    # The sum of C(*s) * C(*t) over the given list is a real positive term.
    assert all(s and t for s, t in boxes)
    assert {i for s, _ in boxes for i in s} == set(V)
    assert {i for _, t in boxes for i in t} == set(V)
    assert set().union(*(set(product(s, t)) for s, t in boxes)) == arrows(g)
    assert not colorable(arrows(g), len(boxes)-1)


def verify(path=Path(__file__).parent / "doc" / "data" / "sieve-census.csv"):
    data = []
    orbits = set()
    special = {"sieve": ORIGINAL, "lower": LOW, "higher": HIGH}
    with path.open(newline="", encoding="utf-8") as file:
        for index, row in enumerate(DictReader(file), start=1):
            assert int(row["class"]) == index
            edges = json.loads(row["core_edges"])
            core = frozenset(tuple(e) for e in edges)
            assert len(core) == len(edges)
            assert not (core & STAR)
            g = core | STAR
            validate(g)
            if row["example"]:
                assert g == special.pop(row["example"])
            orb = orbit(core)
            n = int(row["labeled_graphs"])
            assert n == len(orb) and not orbits.intersection(orb)
            orbits.update(orb)
            m = moments(g)
            assert m[2] == triangle_return(g)
            assert m == tuple(Fraction(row[f"return_{t}"]) for t in range(1, 6))
            cover = json.loads(row["directed_rectangles"])
            check_cover(g, cover)
            k = int(row["products"])
            assert k == len(cover)
            data.append((m, n, k))
    assert not special
    assert len(orbits) == coefficient_count() == 5710
    assert len(data) == 356 and sum(size for _, size, _ in data) == 5710
    by_graph = Counter()
    by_shape = Counter()
    for m, n, k in data:
        by_graph[k] += n
        by_shape[k] += 1
    assert by_graph == {8: 318, 9: 373, 10: 3861, 11: 1158}
    assert by_shape == {8: 31, 9: 41, 10: 216, 11: 68}
    print("Products, labeled graphs, isomorphism classes")
    for k in sorted(by_graph):
        print(k, by_graph[k], by_shape[k])

    print("Step, distinct single readings, single readings with different optima, "
          "distinct prefixes, prefixes with different optima")
    summary = []
    for t in range(1, 6):
        single, joint = defaultdict(set), defaultdict(set)
        for m, size, k in data:
            single[m[t-1]].add(k)
            joint[m[:t]].add(k)
        stats = (len(single), sum(len(x)>1 for x in single.values()),
                 len(joint), sum(len(x)>1 for x in joint.values()))
        summary.append(stats)
        print(t, *stats)
    assert summary == [(1, 1, 1, 1), (66, 47, 66, 47), (270, 41, 305, 22),
                       (351, 2, 356, 0), (356, 0, 356, 0)]
    sieve = moments(ORIGINAL)
    assert sieve[2] == Fraction(29, 495)
    assert [sum(m[t] == sieve[t] for m, _, _ in data) for t in range(5)] == [
        356, 4, 1, 1, 1]
    assert min(abs(m[2] - sieve[2]) for m, _, _ in data if m != sieve) == Fraction(1, 7920)
    print("Sieve, unique class at step three:", sieve[2])
    assert sieve[4] == Fraction(2831039, 37635840)
    assert [sum(n for m, n, _ in data if m[:t] == sieve[:t]) for t in range(1, 6)] == [
        5710, 72, 24, 24, 24]
    assert sum(m[:3] == sieve[:3] for m, _, _ in data) == 1
    values = sorted(m[4] for m, _, _ in data)
    gap = min(y-x for x, y in zip(values, values[1:]))
    assert gap == Fraction(1, 7527168)
    print("Smallest separation at step five:", gap)
    print("All checks passed.")


if __name__ == "__main__":
    verify()
