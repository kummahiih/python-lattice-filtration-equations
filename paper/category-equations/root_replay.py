"""Finite controls for selection roots of prescribed parent assignments.

Run with python -I -S -B paper/category-equations/root_replay.py.
An eligibility map lists the possible parents of each child. A selection
is a frozenset of (parent, child) pairs, one Boolean coordinate per edge.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def check(condition, witness):
    if not condition:
        raise AssertionError(witness)


def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def assignments(eligible):
    for parents in product(*eligible.values()):
        yield frozenset(zip(parents, eligible))


def fibers(eligible):
    """Direct enumeration independent of the cycle test."""
    groups = defaultdict(set)
    for base in assignments(eligible):
        counts = Counter(p for p, _ in base)
        groups[frozenset(counts.items())].add(base)
    return groups.values()


def majority(x, y, z):
    return (x & y) | (x & z) | (y & z)


def majority_closed(family):
    # A repeated input always wins, so only distinct triples need checking.
    return all(majority(*triple) in family for triple in combinations(family, 3))


def residual_cycles(eligible, base):
    """List simple directed cycles as edge sets, forgetting the starting vertex."""
    arcs = defaultdict(list)
    for child, parents in eligible.items():
        for parent in parents:
            p, c = ("parent", parent), ("child", child)
            edge = (parent, child)
            source, target = (p, c) if edge in base else (c, p)
            arcs[source].append((target, edge))

    cycles = set()

    def visit(start, vertex, seen, path):
        for target, edge in arcs[vertex]:
            if target == start:
                cycles.add(frozenset(path + [edge]))
            elif target not in seen:
                visit(start, target, seen | {target}, path + [edge])

    for child in eligible:
        vertex = ("child", child)
        visit(vertex, vertex, {vertex}, [])
    return cycles


def check_fiber(eligible, family):
    """Compare every representative with the independent majority test."""
    closed = majority_closed(family)
    for base in family:
        cycles = residual_cycles(eligible, base)
        check(all(base ^ cycle in family for cycle in cycles), (eligible, base))
        overlaps = [(a, b) for a, b in combinations(cycles, 2) if a & b]
        check(closed == (not overlaps), (eligible, base, cycles))
        if overlaps:
            for a, b in overlaps:
                forced = majority(base, base ^ a, base ^ b)
                check(forced == base ^ (a & b) and forced not in family, (base, a, b))
        else:
            flips = {base ^ frozenset().union(*part) for part in subsets(cycles)}
            check(flips == family and len(flips) == 2**len(cycles), (eligible, base))
    return closed


def census():
    """All labelled graphs of positive sizes through 3 by 4, allowing idle parents."""
    graphs = total = closed = representatives = 0
    for p in range(1, 4):
        options = [s for s in subsets(range(p)) if s]
        for c in range(1, 5):
            for columns in product(options, repeat=c):
                eligible = dict(enumerate(columns))
                graphs += 1
                for family in fibers(eligible):
                    total += 1
                    representatives += len(family)
                    closed += check_fiber(eligible, family)
    return graphs, total, closed, total - closed, representatives


def sieve(n):
    """One small prime parent per composite. Hub edges are fixed separately."""
    primes = [p for p in range(2, isqrt(n) + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    eligible = {}
    for j in range(4, n + 1):
        options = tuple(p for p in primes if p < j and j % p == 0)
        if options:
            eligible[j] = options
    return eligible


def degrees(n, base):
    edges = base | {(1, j) for j in range(2, n + 1)}
    return Counter(v for edge in edges for v in edge)


def sieve_examples():
    """The first shared margin and first failure of majority closure."""
    collisions, failures = [], []
    for n in range(4, 19):
        for family in fibers(sieve(n)):
            if len(family) > 1:
                collisions.append(n)
            if not majority_closed(family):
                failures.append(n)
    check((min(collisions), min(failures)) == (12, 18), (collisions, failures))
    for n, pair, mass, meet, even in (
        (12, (5, 3), 182, Fraction(91, 578), Fraction(45, 182)),
        (18, (8, 4), 414, Fraction(23, 162), Fraction(16, 69)),
    ):
        eligible = sieve(n)
        family = {s for s in assignments(eligible)
                  if sum(p == 3 and j % 6 == 0 for p, j in s) == 1}
        check(family in fibers(eligible) and len(family) == n // 6, family)
        check(check_fiber(eligible, family) == (n == 12), n)
        if n == 18:
            forced = majority(*family)
            check(all((2, j) in forced for j in (6, 12, 18)), forced)
        for base in family:
            d = degrees(n, base)
            squares = sum(v*v for v in d.values())
            check((d[2], d[3]) == pair and squares == mass, d)
            check(Fraction(squares, sum(d.values())**2) == meet, d)
            check(Fraction(sum(d[j]**2 for j in range(2, n + 1, 2)), squares) == even, d)
        print(f"N={n}, {len(family)} assignments, squared-degree sum {mass}, "
              f"coincidence {meet}, even given coincidence {even}")


def prefix_example():
    """Construct independent prefix chains from eligibility alone."""
    eligible = sieve(30)
    bits = [(j, t) for j, options in eligible.items() for t in range(1, len(options))]
    arrows = [((j, t), (j, t - 1)) for j, t in bits if t > 1]
    decoded = set()
    tested = accepted = 0
    for selection in subsets(bits):
        tested += 1
        if any(x in selection and y not in selection for x, y in arrows):
            continue
        accepted += 1
        rank = Counter(j for j, _ in selection)
        decoded.add(frozenset((options[rank[j]], j) for j, options in eligible.items()))
    check((len(bits), len(arrows), tested, accepted) == (9, 1, 512, 384), bits)
    check(len(decoded) == accepted and decoded == set(assignments(eligible)), arrows)
    return len(bits), len(arrows), accepted, tested


def two_blocks():
    """Test the mixed cycle lengths without enumerating all assignments at 169."""
    for n in range(121, 169):
        graph = sieve(n)
        active = sorted({p for options in graph.values() for p in options})
        check(active == [2, 3, 5, 7, 11], (n, active))
        for q in active[1:]:
            check(all(graph[k*q] == (2, q) for k in (2, 4, 8)), (n, q))

    eligible = sieve(169)
    blocks = ({2}, {3, 13}, {5, 7, 11})
    ties = {39: 3, 117: 13, 35: 5, 77: 7, 55: 11}
    chosen = {}
    for child, options in eligible.items():
        block = next(b for b in blocks if not b.isdisjoint(options))
        first = block.intersection(options)
        check((len(first) > 1) == (child in ties), (child, first))
        chosen[child] = ties[child] if child in ties else next(iter(first))
        check(chosen[child] in first, (child, first))
    base = frozenset((p, j) for j, p in chosen.items())
    cycles = residual_cycles(eligible, base)
    pair = frozenset(product((3, 13), (39, 117)))
    triangle = frozenset({(5, 35), (7, 35), (7, 77), (11, 77), (11, 55), (5, 55)})
    check(cycles == {pair, triangle}, cycles)
    family = {base ^ frozenset().union(*part) for part in subsets(cycles)}
    check(len(family) == 4 and check_fiber(eligible, family), family)
    active = sorted({p for options in eligible.values() for p in options})
    check(active == [2, 3, 5, 7, 11, 13], active)
    target = (84, 27, 9, 6, 3, 6)
    original = degrees(169, base)
    for selection in family:
        d = degrees(169, selection)
        check(tuple(d[p] for p in active) == target and d == original, d)
    # Each signed switch is the new incidence vector minus the original one.
    edges = [(p, j) for j, options in eligible.items() for p in options]
    vectors = [[int(e in selection) - int(e in base) for e in edges]
               for selection in (base ^ pair, base ^ triangle)]
    gram = [[sum(x*y for x, y in zip(u, v)) for v in vectors] for u in vectors]
    check(gram == [[4, 0], [0, 6]], gram)
    return target, len(family), gram


def translated_supports():
    """Check only the support obstruction, without evaluating amplitudes."""
    u, v = (27, 75, 123), (5, 55, 95)
    sets = []
    for shift in (0, 30, 60):
        left = {(x + shift) % 150 for x in u}
        right = {(x + shift) % 150 for x in v}
        check(all(x % 6 == 3 for x in left), left)
        check(all(x % 30 in (5, 25) for x in right), right)
        sets.append(left | right)
    forced = majority(*sets)
    check(forced == {5}, sets)
    return forced


def main():
    graphs, total, closed, failed, bases = census()
    check((graphs, total, closed, failed, bases) == (2924, 14844, 12764, 2080, 22964),
          (graphs, total, closed, failed, bases))
    print(f"{graphs} graphs, {total} fibers, {closed} majority-closed, "
          f"{failed} failures, {bases} representatives")
    sieve_examples()
    bits, arrows, roots, tested = prefix_example()
    print(f"N=30, {bits} prefix bits, {arrows} arrow, {roots} roots among {tested} selections")
    target, count, gram = two_blocks()
    print(f"N=169, active degrees {target}, {count} assignments, switch Gram {gram}")
    print("Translated support majority", translated_supports())


if __name__ == "__main__":
    main()
