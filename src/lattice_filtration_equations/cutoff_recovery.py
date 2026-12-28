"""CCXXI. Exact observation partitions and cutoff recovery.

Parameters called tests are ordered dictionaries of name -> reading function.
Use distinct hashable states and hashable readings. Group by an existing
record before constructing pair labels. Only the small residual problems
are intended for the exhaustive category equation search.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import partial
from itertools import combinations
from math import gcd, lcm

from .categorical_foundations import Frame
from .tied_roots import edges, pair, params, recover

ROWS = (3, 5, 7, 9)


def identity(x):
    return x


def fibers(cases, read):
    """The nonempty fibers of a reading, in first occurrence order."""
    groups = defaultdict(list)
    for x in cases:
        groups[read(x)].append(x)
    return dict(groups)


def profile(cases, read):
    """Return {squared length: quotient rank} for the fiber indicators."""
    return dict(sorted(Counter(map(len, fibers(cases, read).values())).items()))


def unresolved(cases, read, target=identity):
    """One unordered label per pair with equal records but unequal targets."""
    for group in fibers(cases, read).values():
        for x, y in combinations(group, 2):
            if target(x) != target(y):
                yield x, y


class PairEquation:
    """On one frame, remove exactly the pair labels each test separates."""

    def __init__(self, pairs, tests):
        self.frame = Frame(pairs)
        C = self.frame.C
        self.pending = C(*self.frame.labels)
        self.separates = {
            name: C(*((x, y) for x, y in self.frame.labels if read(x) != read(y)))
            for name, read in tests.items()
        }

    def remaining(self, names):
        covered = self.frame.C()
        for name in names:
            covered = covered + self.separates[name]
        return self.pending - covered

    def scores(self):
        """Number of unresolved target pairs separated, before seeing an outcome."""
        return {name: len(term.sources) for name, term in self.separates.items()}

    def minimum(self):
        """All shortest sufficient extensions. [()] means done, [] impossible."""
        for size in range(len(self.separates) + 1):
            answers = [s for s in combinations(self.separates, size)
                       if self.remaining(s) == self.frame.C()]
            if answers:
                return answers
        return []


def two_step(cases, first, tests, target=identity):
    """Map unresolved first readings to a sufficient next test, or return None.

    Stop on unlisted attained readings. Break ties by test insertion order.
    A failure means no depth-two decision tree with this first test works.
    """
    plan = {}
    rest = {k: v for k, v in tests.items() if k != first}
    for value, group in fibers(cases, tests[first]).items():
        if len(group) == 1 or all(target(x) == target(group[0]) for x in group):
            continue
        equation = PairEquation(unresolved(group, lambda x: None, target), rest)
        for name, score in equation.scores().items():
            if score == len(equation.frame.labels):
                plan[value] = name
                break
        else:
            return None
    return plan


def root_tests(rows=ROWS):
    """One measurement returns the ordered pair of unconditional roots."""
    return {n: partial(pair, n) for n in rows}


@dataclass(frozen=True)
class Record:
    roots: tuple[tuple[Fraction, Fraction], ...]
    bits: tuple[int, ...]
    entry: tuple[int, ...]
    diagonal: tuple[int, ...]


def record(x, rows=ROWS):
    """Read the same cutoff four ways. Axes alternate retained and deleted."""
    rows = tuple(rows)
    if not rows or len(set(rows)) != len(rows):
        raise ValueError("Specify distinct live rows")
    roots = tuple(pair(n, x) for n in rows)
    # The tagged Gram of CXCIV is diagonal. Equal lengths enter together.
    diagonal = tuple(1 + (x // n + i) // 2 for n in rows for i in (1, 0))
    order = {d: j for j, d in enumerate(sorted(set(diagonal)), 1)}
    entry = tuple(order[d] for d in diagonal)
    return Record(roots, tuple(int(r != d) for r, d in roots), entry, diagonal)


def joint_ties(readings):
    """Invert a nonempty {odd row: positive exact tied root} without a cap.

    Distinct scaled readings give a short list of edge counts. Otherwise
    use one virtual row and filter its complete inverse by the remainder.
    As for recover(), an extremely small fraction may be impractical.
    """
    if not readings:
        raise ValueError("Supply at least one tied reading")
    scaled = {}
    for n, q in readings.items():
        w, t = params(n, q)  # validates the row and exact rational
        scaled[n] = Fraction(w, 4*t)  # n*q, with unbounded components
    a = min(scaled, key=scaled.get)
    b = max(scaled, key=scaled.get)
    gap = scaled[b] - scaled[a]
    if not gap:
        row = lcm(*scaled)
        return [x for x in recover(row, scaled[a] / row) if x % row < min(scaled)]

    answers = []
    for d in range(2*gcd(a, b), a, 2*gcd(a, b)):
        e = d / (4*gap)
        if e.denominator != 1:
            continue
        lo, hi = max(scaled), e.numerator + 1  # E(x) >= x - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if edges(mid) < e:
                lo = mid + 1
            else:
                hi = mid
        if edges(lo) == e and all(pair(n, lo) == (q, q) for n, q in readings.items()):
            answers.append(lo)
    return answers


def row_three_followup(q):
    """Complete inverse of an exact tie on row 3 for N >= 9, and optional row.

    The returned row has length two on every candidate. A singleton needs
    no further reading. An empty list means the tie is inconsistent.
    """
    candidates = [x for x in recover(3, q) if x >= 9]
    if len(candidates) < 2:
        return candidates, None
    half = 3 * (candidates[0] // 6)
    row = half if half % 2 else half - 1
    if not 2 * row <= candidates[0] <= candidates[-1] < 3 * row:
        raise AssertionError("Row-three diameter bound failed")
    return candidates, row


def collisions(limit):
    """All pairs of distinct cutoffs indistinguishable per row on [9, limit].

    Use a divisor sieve for the independent large-range scan. Unequal roots
    already force the mass. On a tie the reduced length / edge count is
    four times either root. Store only one row's index at a time.
    """
    if type(limit) is not int or limit < 9:
        raise ValueError("Expected an integer limit >= 9")
    edges = [0] * (limit + 1)
    for d in range(2, limit + 1):
        for x in range(d, limit + 1, d):
            edges[x] += 1
    for x in range(2, limit + 1):
        edges[x] += edges[x - 1]

    result = {}
    for n in ROWS:
        seen = defaultdict(list)
        pairs = set()
        for x in range(9, limit + 1):
            length = x // n
            if length % 2:
                continue
            g = gcd(length, edges[x])
            key = length // g, edges[x] // g
            group = seen[key]
            pairs.update((y, x) for y in group)
            group.append(x)
        result[n] = pairs
    return result


def main():
    xs = range(9, 4096)
    table = {x: record(x) for x in xs}
    for field in ("bits", "entry", "diagonal", "roots"):
        sizes = profile(xs, lambda x: getattr(table[x], field))
        print(field, "records", sum(sizes.values()), "largest fiber", max(sizes))
    tests = root_tests()
    for n, read in tests.items():
        eq = PairEquation(unresolved(xs, read), tests)
        print(n, "fiber profile", profile(xs, read), "shortest extensions", eq.minimum())
    small = range(25, 122)
    tests = root_tests((13, 15, 25))
    plan = two_step(small, 25, tests)
    for value, group in fibers(small, tests[25]).items():
        if value in plan:
            print("After row 25", group, "ask row", plan[value])
    print("Row 3 tie at 3/404, possible cutoffs and next row:",
          row_three_followup(Fraction(3, 404)))


if __name__ == "__main__":
    main()
