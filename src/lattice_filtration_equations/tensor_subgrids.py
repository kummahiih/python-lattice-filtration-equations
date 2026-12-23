"""CCXI. Local tests and exact certificates for three or four levels per factor."""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product

from .semantics import context_equal
from .tensor_filters import _diagonal, _marked, tensor_filter


def _validate(table, *, allow_five=False):
    rows = tuple(tuple(row) for row in table)
    n = len(rows)
    widths = (3, 4, 5) if allow_five else (3, 4)
    if n not in (3, 4) or len(rows[0]) not in widths:
        raise ValueError(f"Expected three or four rows and a width in {widths}")
    m = len(rows[0])
    if any(len(row) != m for row in rows):
        raise ValueError("Expected a rectangular table")
    times = tuple(t for row in rows for t in row)
    if (any(type(t) is not int or not 1 <= t <= n*m for t in times)
            or set(times) != set(range(1, max(times)+1))):
        raise ValueError("Use consecutive entry times starting at one")
    for k, t in enumerate(times):
        if (k >= m and times[k-m] >= t) or (k % m and times[k-1] >= t):
            raise ValueError("Entry times must increase strictly along rows and columns")
    return n, m, times


def _ranks(values):
    index = {x: i for i, x in enumerate(sorted(set(values)), 1)}
    return tuple(index[x] for x in values)


def subgrids(table, height=3, width=3):
    """Select arbitrary increasing row and column indices, preserving ties."""
    n, m, times = _validate(table, allow_five=True)
    if (type(height) is not int or type(width) is not int
            or not (3 <= height <= n and 3 <= width <= m)):
        raise ValueError("Expected a subgrid with at least three levels per factor")
    for rows in combinations(range(n), height):
        for cols in combinations(range(m), width):
            t = _ranks([times[i*m+j] for i in rows for j in cols])
            yield tuple(t[k:k+width] for k in range(0, len(t), width))


# Mallows and Vanderbei's T3, T41 and T42 in one-based cell notation.
# Each consecutive pair is one requested arrow. Test both orientations.
_TRIPLE = (12, 21, 23, 32, 31, 13)
_RECTANGLES = ((12, 21, 24, 33, 23, 14, 31, 22),
               (13, 21, 24, 32, 22, 14, 31, 23))


@cache
def _patterns(n, m):
    def embed(rule, height, width, transpose=False):
        for rows in combinations(range(n), height):
            for cols in combinations(range(m), width):
                def index(i, j):
                    if transpose:
                        i, j = j, i
                    return rows[i-1]*m + cols[j-1]
                yield tuple(index(*divmod(cell, 10)) for cell in rule)

    triples = tuple(embed(_TRIPLE, 3, 3))
    rectangles = []
    for rule in _RECTANGLES:
        rectangles.extend(embed(rule, 3, 4))
        rectangles.extend(embed(rule, 4, 3, transpose=True))
    return triples, rectangles


def _conflict(t, patterns):
    """One weak orientation holds with at least one strict inequality."""
    for rule in patterns:
        forward = backward = True
        for k in range(0, len(rule), 2):
            u, v = rule[k], rule[k+1]
            forward &= t[u] <= t[v]
            backward &= t[v] <= t[u]
            if not (forward or backward):
                break
        if forward != backward:
            a, b = rule[::2], rule[1::2]
            return tuple(zip(a, b) if forward else zip(b, a))
    return ()


_TRANSVERSALS = tuple(tuple(4*i+j for i, j in enumerate(p)) for p in permutations(range(4)))


def _four_by_four(t):
    """Pair two transversals by increasing entry time, in either direction."""
    ordered = [sorted(p, key=t.__getitem__) for p in _TRANSVERSALS]
    for left, right in permutations(ordered, 2):
        pairs = tuple(zip(left, right))
        if all(t[i] <= t[j] for i, j in pairs) and any(t[i] < t[j] for i, j in pairs):
            return pairs
    return ()


def _components(n, m):
    limit = {(3, 3): 5, (3, 4): 8, (4, 3): 8, (4, 4): 13}[n, m]
    for a in combinations_with_replacement(range(limit+1), n-1):
        for b in combinations_with_replacement(range(limit-a[-1]+1), m-1):
            yield (0,) + a, (0,) + b


class _ScorePool:
    """Combine small nondecreasing score tables into a strictly ordered witness."""

    def __init__(self, n, m, components=None):
        self.items = []
        # Bit k of less[i][j] says table k strictly separates cells i and j.
        self.less = [[0]*(n*m) for _ in range(n*m)]
        if components is None:
            components = _components(n, m)
        for rows, cols in components:
            scores = tuple(x+y for x in rows for y in cols)
            if self.cover(scores) is not None:
                continue
            bit = 1 << len(self.items)
            self.items.append((rows, cols))
            for i, x in enumerate(scores):
                for j, y in enumerate(scores):
                    if x < y:
                        self.less[i][j] |= bit

    def cover(self, t):
        """Keep ties intact, forbid reversals and cover every strict step."""
        order = sorted(range(len(t)), key=t.__getitem__)
        allowed = (1 << len(self.items)) - 1
        strict = []
        for i, j in zip(order, order[1:]):
            allowed &= ~self.less[j][i]
            if t[i] == t[j]:
                allowed &= ~self.less[i][j]
            else:
                strict.append(self.less[i][j])
        used = 0
        for mask in strict:
            if not used & mask:
                choices = allowed & mask
                if not choices:
                    return None
                used |= choices & -choices  # Pick the first available separator.
        return used

    def witness(self, t):
        used = self.cover(t)
        if used is None:
            return None
        parts = []
        while used:
            k = used.bit_length()-1
            parts.append(self.items[k])
            used ^= 1 << k
        return tuple(tuple(map(sum, zip(*side))) for side in zip(*parts))


@cache
def _pool(n, m):
    return _ScorePool(n, m)


def _classify(n, m, t):
    """Return a reason and arrows for rejection, or None and additive scores."""
    for reason, patterns in zip(("3x3", "rectangle"), _patterns(n, m)):
        arrows = _conflict(t, patterns)
        if arrows:
            return reason, arrows
    scores = _pool(n, m).witness(t)
    if scores is not None:
        return None, scores
    if n == m == 4:
        arrows = _four_by_four(t)
        if arrows:
            return "transversal", arrows
    # A finite search miss is never used as a proof of impossibility.
    raise AssertionError(f"No certificate for {t}")


@dataclass(frozen=True)
class Certificate:
    """Two Gram diagonals for success or balanced one-based arrows for failure."""

    weights: tuple | None = None
    arrows: tuple = ()

    def verify(self, table):
        """Replay the certificate with the CCX category and lattice operations."""
        n, m, t = _validate(table, allow_five=True)
        cells = tuple(product(range(1, n+1), range(1, m+1)))
        net = _marked(_diagonal(t), cells)
        if self.weights is not None:
            if self.arrows or len(self.weights) != 2:
                return False
            a, b = self.weights
            if len(a) != n or len(b) != m or any(type(x) is not int or x <= 0 for x in (*a, *b)):
                return False
            actual = tensor_filter(a, b, frame=net.frame).metric
            return context_equal(net.term, actual.term)
        if not self.arrows or any(cell not in net.frame.universe
                                  for pair in self.arrows for cell in pair):
            return False
        for axis in (0, 1):
            if (Counter(u[axis] for u, v in self.arrows)
                    != Counter(v[axis] for u, v in self.arrows)):
                return False
        reverse = tuple((v, u) for u, v in self.arrows)
        zero = net.frame.C()
        return (context_equal(net.missing(self.arrows), zero)
                and not context_equal(net.missing(reverse), zero))


def decide(table):
    """Return an independently replayable certificate for a marked entry table."""
    n, m, t = _validate(table)
    reason, data = _classify(n, m, t)
    if reason:
        def cell(k):
            return k//m+1, k%m+1
        return Certificate(arrows=tuple((cell(i), cell(j)) for i, j in data))
    return Certificate(weights=tuple(tuple(2**x for x in side) for side in data))


def _flags(n, m):
    """Choose each nonempty subset of the currently minimal unfilled cells."""
    @cache
    def steps(widths):
        ready = [i for i, w in enumerate(widths) if w < m and (i == 0 or w < widths[i-1])]
        out = []
        for k in range(1, len(ready)+1):
            for rows in combinations(ready, k):
                cells = tuple(i*m+widths[i] for i in rows)
                after = tuple(w + (i in rows) for i, w in enumerate(widths))
                out.append((cells, after))
        return out

    t = [0]*(n*m)

    def visit(widths, time):
        if widths[-1] == m:
            yield tuple(t)
            return
        for cells, after in steps(widths):
            for i in cells:
                t[i] = time
            yield from visit(after, time+1)
    yield from visit((0,)*n, 1)


def census(n, m):
    """Recheck every certificate and count by (last entry time, rejection reason).

    None denotes a realization. Rejections are '3x3', 'rectangle' or 'transversal'.
    """
    if type(n) is not int or type(m) is not int or n not in (3, 4) or m not in (3, 4):
        raise ValueError("Expected three or four rows and columns")
    counts = Counter()
    for t in _flags(n, m):
        reason, data = _classify(n, m, t)
        if reason:
            shifts = [t[j] - t[i] for i, j in data]
            valid = min(shifts) >= 0 and max(shifts) > 0
            for coordinate in (lambda i: i//m, lambda i: i%m):
                valid &= (sorted(coordinate(i) for i, j in data)
                          == sorted(coordinate(j) for i, j in data))
        else:
            a, b = data
            valid = _ranks([x+y for x in a for y in b]) == t
        if not valid:
            raise AssertionError(f"Bad certificate for {t}")
        counts[t[-1], reason] += 1
    return counts


def main():
    print("Shape | Ties allowed | Candidates | Pass 3x3 | Pass rectangles too | Realizable")
    for n, m in ((3, 4), (4, 4)):
        counts = census(n, m)
        for ties in (False, True):
            tally = Counter()
            for (last, reason), count in counts.items():
                if ties or last == n*m:
                    tally[reason] += count
            total = sum(tally.values())
            local = total - tally["3x3"]
            print(f"{n}x{m}", ties, total, local, local - tally["rectangle"], tally[None], sep=" | ")


if __name__ == "__main__":
    main()
