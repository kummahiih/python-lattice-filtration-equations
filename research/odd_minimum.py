"""CCXXII. Exhaust the small supports needed in the odd torsion proof.

Run with Python and the project's pinned SymPy. This uses the raw pair
incidence and a Hermite basis, independently of the category/Smith code.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import prod

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form


def patterns(a, b, c, limit):
    """AB projections up to permuting A and B. Encode rows as bit masks."""
    masks = [x for x in range(1 << b) if x.bit_count() >= 2]
    for rows in combinations_with_replacement(masks, a):
        if not a+b+c-1 <= sum(x.bit_count() for x in rows) <= limit//2:
            continue
        if any(sum((x >> j) & 1 for x in rows) < 2 for j in range(b)):
            continue

        def reorder(order):
            def permute(x):
                return sum(((x >> j) & 1) << i for i, j in enumerate(order))
            return tuple(sorted(map(permute, rows)))

        if rows == min(map(reorder, permutations(range(b)))):
            yield [(i, j) for i, row in enumerate(rows) for j in range(b) if row >> j & 1]


def supports(a, b, c, limit):
    """Distinct C slices, each a subgraph of the attained AB pairs."""
    for edges in patterns(a, b, c, limit):
        e = len(edges)
        options = []
        for k in range(4, min(e, limit-4*(c-1))+1):
            for indices in combinations(range(e), k):
                left = Counter(edges[i][0] for i in indices)
                right = Counter(edges[i][1] for i in indices)
                if min(left.values()) >= 2 and min(right.values()) >= 2:
                    mask = sum(1 << i for i in indices)
                    options.append((k, mask, k-len(left)-len(right)+1))

        def extend(start, remaining, size, budget, seen, twice, chosen):
            if remaining == 0:
                if twice == (1 << e) - 1:
                    yield [(x, y, z) for z, m in enumerate(chosen)
                           for i, (x, y) in enumerate(edges) if m >> i & 1]
                return
            for index in range(start, len(options)):
                k, mask, cost = options[index]
                if size + k*remaining > limit:  # ordered by slice size
                    break
                if cost + remaining-1 > budget:  # each future cost >= 1
                    continue
                yield from extend(index+1, remaining-1, size+k, budget-cost,
                                  seen | mask, twice | (seen & mask), chosen + (mask,))

        yield from extend(0, c, 0, e-a-b+1, 0, 0, ())


def index(points):
    """Zero denotes failure of rational row independence."""
    rows = [((a, b, None), (a, None, c), (None, b, c)) for a, b, c in points]
    pairs = tuple(dict.fromkeys(pair for row in rows for pair in row))
    matrix = Matrix([[int(pair in row) for pair in pairs] for row in rows])
    h = hermite_normal_form(matrix)
    if h.cols < h.rows:
        return 0
    if not h.is_upper:
        raise ArithmeticError("Expected upper triangular column Hermite basis")
    return abs(prod(map(int, h.diagonal())))


def census(limit, shapes=None):
    if shapes is None:
        shapes = combinations_with_replacement(range(3, limit//4 + 1), 3)
    counts = Counter()
    for a, b, c in shapes:
        if a+b+c-1 > limit//2:
            continue
        for points in supports(a, b, c, limit):
            counts[len(points), index(points)] += 1
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    small = census(23)
    control = census(24, [(3, 3, 4)])
    print("All reduced candidates through 23 by (size, index):", small)
    print("Control, shape (3,3,4) through 24:", control)
    if small != {(16, 2): 1, (18, 0): 2, (18, 2): 6, (19, 0): 18, (20, 0): 25,
                 (20, 2): 8, (22, 0): 71, (22, 2): 76, (23, 0): 66, (23, 2): 24}:
        raise AssertionError("Unexpected small-support census")
    if control.get((24, 3)) != 9:
        raise AssertionError("Missing odd-torsion controls")
