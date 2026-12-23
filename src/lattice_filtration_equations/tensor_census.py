"""CCXII. Exact 4×5 census and the coarsenings of the exceptional orders."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd

from .tensor_cancellation import CELLS, rules
from .tensor_subgrids import _ScorePool, _ranks


def _components():
    """Small candidate score tables. Only explicit successful witnesses count."""
    def repeat(levels, n):
        for extra in combinations_with_replacement(levels, n-len(levels)):
            yield tuple(sorted(levels+extra))

    # Search compressed lists first. Skip large common scales and candidates
    # with few coincidences. This heuristic never decides infeasibility.
    for x, y in product(range(4), range(5)):
        for a in combinations(range(1, 25), x):
            rows = (0,) + a
            if gcd(*rows) > 1:
                continue
            for b in combinations(range(1, 25-rows[-1]), y):
                cols = (0,) + b
                if gcd(*cols) > 1 or len({i+j for i in rows for j in cols}) > x*y+2:
                    continue
                yield from product(repeat(rows, 4), repeat(cols, 5))


def _oriented():
    index = {x: i for i, x in enumerate(CELLS)}
    for pairs in rules():
        edges = tuple((index[u], index[v]) for u, v in pairs)
        yield edges
        yield tuple((v, u) for u, v in edges)


def _check_success(pool, t):
    parts = pool.witness(t)
    if parts is None or _ranks([a+b for a in parts[0] for b in parts[1]]) != tuple(t):
        raise AssertionError(f"Unverified candidate {t}")


def _coarsenings(order):
    """Merge runs of consecutive cells only when no two are comparable."""
    t = [0]*20

    def extend(start, time):
        if start == 20:
            yield tuple(t)
            return
        for end in range(start, 20):
            j = order[end]
            if any(i//5 <= j//5 and i%5 <= j%5 for i in order[start:end]):
                break
            t[j] = time
            yield from extend(end+1, time+1)
    yield from extend(0, 1)


def _wide_orders(exceptional, oriented):
    """Collect all distinct weak orders requiring six comparisons, including strict ones."""
    # A strict rule remains a weak obstruction unless every edge becomes tied.
    # A new obstruction may appear when some reversed comparisons become ties.
    short = [e for e in oriented if len(e) < 6]
    found = set()
    for order, rule in exceptional:
        for t in _coarsenings(order):
            if all(t[u] == t[v] for u, v in rule):
                continue
            if any(all(t[u] <= t[v] for u, v in edges)
                   and any(t[u] < t[v] for u, v in edges) for edges in short):
                continue
            found.add(t)
    return found


def census():
    """Count strict orders by first failed rule and wide orders by number of stages."""
    pool = _ScorePool(4, 5, _components())
    oriented = tuple(_oriented())
    # Bit k represents one orientation of one rule. If v is placed while
    # its requested predecessor u remains unplaced, clear that bit for good.
    forbidden = [[0]*20 for _ in range(20)]
    for k, rule in enumerate(oriented):
        for u, v in rule:
            forbidden[v][u] |= 1 << k

    @cache
    def steps(widths):
        out = []
        for i, w in enumerate(widths):
            if w == 5 or (i and w == widths[i-1]):
                continue
            v = 5*i+w
            remove = 0
            for u, mask in enumerate(forbidden[v]):
                if u%5 >= widths[u//5]:
                    remove |= mask
            after = widths[:i]+(w+1,)+widths[i+1:]
            out.append((v, after, ~remove))
        return out

    counts = Counter()
    exceptional = []
    order = [0]*20
    t = [0]*20

    def visit(widths, depth, live):
        if depth == 20:
            if not live:
                _check_success(pool, t)
                counts[0] += 1
                return
            rule = oriented[(live & -live).bit_length()-1]
            counts[len(rule)] += 1
            if len(rule) == 6:
                # A single adjacent swap changes just this comparison.
                for u, v in rule:
                    if t[v] != t[u]+1:
                        raise AssertionError("Expected adjacent cells")
                    t[u], t[v] = t[v], t[u]
                    _check_success(pool, t)
                    t[u], t[v] = t[v], t[u]
                exceptional.append((tuple(order), rule))
            return
        for v, after, keep in steps(widths):
            t[v] = depth+1
            order[depth] = v
            visit(after, depth+1, live & keep)

    visit((0,)*4, 0, (1 << len(oriented))-1)
    wide = _wide_orders(exceptional, oriented)
    return counts, Counter(map(max, wide))


def main():
    strict, wide = census()
    print("Strict orders", sum(strict.values()))
    print("Excluded by 3, 4, 6 pairs", strict[3], strict[4], strict[6])
    print("Integer witnesses", strict[0])
    print("Six pairs needed, including ties", sum(wide.values()))
    print("By stage count", sorted(wide.items()))


if __name__ == "__main__":
    main()
