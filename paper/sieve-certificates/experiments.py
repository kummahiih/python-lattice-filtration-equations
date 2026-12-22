"""Finite experiments for the paper. Python 3.10+, standard library only.

small_pair is the constructive proof on one *already known* failing strong
semicomplete component. The exhaustive test driver is intentionally separate
from the project compiler and does not run in linear time.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt


def require(condition, data):
    if not condition:
        raise AssertionError(data)


def small_pair(vertices, arcs):
    """Return two cycles of (tail, child, head) triples on a failing component.

    Requires a strongly connected, loopless, labelled semicomplete input.
    Repeated endpoints are permitted. Every child has a unique base parent.
    """
    s = len(vertices)
    if s < 2 or len(arcs) <= s:
        raise ValueError("Expected more internal arcs than vertices")
    edge = {(p, q): (p, j, q) for p, j, q in arcs}

    def cycle(*row):
        return tuple(edge[u, v] for u, v in zip(row, row[1:] + row[:1]))

    if s == 2:
        first = cycle(*vertices)
    else:
        p = min(vertices)
        u, v = next((x, y) for x, y in edge if (p, x) in edge and (y, p) in edge)
        first = cycle(p, u, v)
    core = {x for x, _, _ in first}
    for arc in arcs:
        x, _, y = arc
        if x in core and y in core and arc not in first:
            # A parallel copy replaces one leg. A reverse arc makes a digon.
            if edge[x, y] in first:
                return first, tuple(arc if a == edge[x, y] else a for a in first)
            return first, cycle(x, y)

    receivers = set()
    for z in vertices:
        if z in core:
            continue
        for x, _, y in first:
            if (x, z) in edge and (z, y) in edge:
                w, = core - {x, y}
                second = cycle(x, z, w) if (z, w) in edge else cycle(y, w, z)
                return first, second
        if (first[0][0], z) in edge:
            receivers.add(z)
    r, t = next((x, y) for x, y in edge
                if x in receivers and y not in core and y not in receivers)
    return cycle(first[0][0], r, t), cycle(first[1][0], r, t)


def vote(a, b, c):
    return (a & b) | (a & c) | (b & c)


def totals(row):
    return Counter(p for p, _ in row), Counter(j for _, j in row)


def check_pair(vertices, arcs):
    first, second = small_pair(vertices, arcs)
    available = set(arcs)
    base = frozenset((p, j) for p, j, _ in arcs)
    rows = [base]
    for cycle in (first, second):
        require(2 <= len(cycle) <= 3 and set(cycle) <= available, cycle)
        require(len({x for x, _, _ in cycle}) == len(cycle), cycle)
        require(all(a[2] == b[0] for a, b in zip(cycle, cycle[1:] + cycle[:1])), cycle)
        lifted = frozenset((v, j) for x, j, y in cycle for v in (x, y))
        rows.append(base ^ lifted)
    require(set(first) & set(second) and len(set(rows)) == 3, rows)
    require(all(totals(row) == totals(base) for row in rows), rows)
    require(totals(vote(*rows)) != totals(base), rows)
    width = len({j for _, j, _ in first + second})
    require(width <= 5, first + second)
    return width


def strong(vertices, edges):
    def reach(reverse):
        reached = {vertices[0]}
        for _ in vertices:
            for a, b in edges:
                x, y = (b, a) if reverse else (a, b)
                if x in reached:
                    reached.add(y)
        return len(reached) == len(vertices)
    return reach(False) and reach(True)


def census():
    strong_count = failed = duplicates = 0
    for s in range(2, 6):
        vertices = tuple(range(s))
        pairs = tuple(combinations(vertices, 2))
        for codes in product((1, 2, 3), repeat=len(pairs)):
            edges = [(x, y) for (a, b), code in zip(pairs, codes)
                     for x, y, flag in ((a, b, 1), (b, a, 2)) if code & flag]
            if not strong(vertices, edges):
                continue
            strong_count += 1
            arcs = [(x, i, y) for i, (x, y) in enumerate(edges)]
            if len(arcs) > s:
                failed += 1
                check_pair(vertices, arcs)
                # All alternatives of a parent now use the same child.
                check_pair(vertices, [(x, x, y) for x, y in edges])
            if s <= 4:
                for x, y in edges:
                    duplicates += 1
                    check_pair(vertices, arcs + [(x, len(arcs), y)])
    require((strong_count, failed, duplicates) == (52528, 52525, 4568),
            (strong_count, failed, duplicates))
    print("strong simple supports, failing supports, single duplications:",
          strong_count, failed, duplicates)


def sieve(n):
    primes = [p for p in range(2, isqrt(n) + 1)
              if all(p % q for q in range(2, isqrt(p) + 1))]
    options = {j: tuple(p for p in primes if p < j and j % p == 0)
               for j in range(4, n + 1)}
    return {j: ps for j, ps in options.items() if ps}


def small_sieves():
    count = rejected = 0
    for n in range(2, 31):
        g = sieve(n)
        fibres = defaultdict(list)
        for choice in product(*g.values()):
            fibres[tuple(sorted(choice))].append(frozenset(zip(choice, g)))
        for rows in fibres.values():
            valid = set(rows)
            closed = all(vote(*triple) in valid for triple in combinations(rows, 3))
            for base in rows:
                count += 1
                arcs = [(p, j, q) for p, j in sorted(base) for q in g[j] if p != q]
                vertices = sorted({p for ps in g.values() for p in ps})
                found = False
                # Enumerate induced subsets here as an independent control.
                for k in range(2, len(vertices) + 1):
                    for part in combinations(vertices, k):
                        sub = [e for e in arcs if e[0] in part and e[2] in part]
                        if len(sub) > k and strong(part, [(x, y) for x, _, y in sub]):
                            require(check_pair(part, sub) <= 4, (n, base))
                            found = True
                require(found != closed, (n, base))
                rejected += found
    require((count, rejected) == (1125, 1014), (count, rejected))
    print("sieves 2..30, bases and rejections:", count, rejected)


def sharp(n):
    g = sieve(n)
    a, b, c, d = large = sorted({p for ps in g.values() for p in ps})[-4:]
    flexible = {x*y for x, y in combinations(large, 2)}
    require({j for j, ps in g.items() if len(ps) > 1 and min(ps) >= a} == flexible, n)
    arcs = [(x, x*y, y) for x, y in ((a,b), (b,c), (c,d), (d,a), (a,c), (b,d))]
    require(check_pair(large, arcs) == 5, arcs)
    assignments = []
    for choices in product(*(g[j] for j in sorted(flexible))):
        if sorted(choices) == [a, a, b, b, c, d]:
            assignments.append(frozenset(zip(choices, sorted(flexible))))
    require(len(assignments) == 4, assignments)
    for x, y, z in combinations(assignments, 3):
        require(len({j for _, j in (x ^ y) | (x ^ z)}) == 5, (x, y, z))
        require(totals(vote(x, y, z)) != totals(x), (x, y, z))
    if n == 169:
        frozen = {(min(ps), j) for j, ps in g.items() if j not in flexible}
        print("169, six children:", sorted(flexible))
        print("169, parent totals:", sorted(totals(frozen | assignments[0])[0].items()))


def anchored_example():
    # Page 6. Keep the remaining columns fixed by giving 2 then 3 priority.
    columns = {j: ps for j, ps in sieve(175).items() if min(ps) >= 5 and len(ps) > 1}
    base = {55: 11, 35: 5, 91: 7, 143: 13, 77: 11, 65: 5, 175: 5}
    require(set(base) == set(columns), columns)
    initial = tuple(base[j] for j in columns)
    rows = [r for r in product(*columns.values()) if sorted(r) == sorted(initial)]
    require(initial in rows and len(rows) == 5, rows)
    widths = {}
    for triple in combinations(rows, 3):
        majority = tuple(Counter(c).most_common(1)[0][0] for c in zip(*triple))
        if majority not in rows:
            widths[triple] = sum(len(set(c)) > 1 for c in zip(*triple))
    anchored = min(w for t, w in widths.items() if initial in t)
    free = min(widths.values())
    require((anchored, free) == (5, 4), widths)
    print("175, minimum width with and without the chosen base:", anchored, free)


def gap():
    # Keep 2 and 3 first. Enumerate the different residual graphs in the gap.
    counts = Counter()
    for n in range(175, 289):
        g = sieve(n)
        cols = {j: ps for j, ps in g.items() if min(ps) >= 5 and len(ps) > 1}
        require(all(len(ps) == 2 for ps in cols.values()), cols)
        counts[tuple(cols.items())] += 1
    for columns, occurrences in counts.items():
        fibres = defaultdict(list)
        for row in product(*(ps for _, ps in columns)):
            fibres[tuple(sorted(row))].append(row)
        strong_fibres = 0
        for rows in fibres.values():
            edges = [(p, next(q for q in ps if p != q))
                     for (_, ps), p in zip(columns, rows[0])]
            if not strong((5, 7, 11, 13), edges):
                continue
            strong_fibres += 1
            def obstruction(triple):
                tally = [Counter(col).most_common(1)[0][0] for col in zip(*triple)]
                return sorted(tally) != sorted(rows[0])
            require(any(sum(len(set(col)) > 1 for col in zip(*triple)) <= 4
                        and obstruction(triple) for triple in combinations(rows, 3)), rows)
        print("gap: columns, cutoffs, strong fibres:", len(columns), occurrences, strong_fibres)


if __name__ == "__main__":
    census()
    small_sieves()
    anchored_example()
    gap()
    for cutoff in range(169, 175):
        sharp(cutoff)
    for cutoff in range(289, 1001):
        sharp(cutoff)
    print("sharp examples checked at 169..174 and 289..1000")
