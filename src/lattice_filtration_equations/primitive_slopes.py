"""CCXXIII. Repeated slopes and the one possible unresolved block after row 3."""
from fractions import Fraction
from functools import cache
from math import gcd, lcm

from .categorical_foundations import Frame
from .cutoff_recovery import identity
from .short_separators import _error
from .tied_roots import tied


# The proof in doc/primitive-slopes.md gives the absolute rounding budget
# for a block start in [10**4, 10**12]. No platform logarithm or exp.
_SCALE = 10**24
_LOG2 = sum(2*_SCALE//(i*3**i) for i in range(1, 50, 2))


@cache
def _constant():
    """Lower approximation to (2*EulerGamma - 2) * scale."""
    n = 2**20
    h = sum(_SCALE//i for i in range(1, n+1))
    return 2*h - 40*(_LOG2+26) - _SCALE//n - 2*_SCALE


def _center(p, step):
    """Approximate exp(p/step - c) by range reduction and a Taylor sum."""
    h, u = divmod(p*_SCALE//step - _constant(), _LOG2)
    term = total = _SCALE
    for i in range(1, 25):
        term = term*u//(i*_SCALE)
        total += term
    return (total << h)//_SCALE


def slope_windows(period, width, limit, max_denominator):
    """One progression of possible indices per reduced slope with room for two.

    Both block starts period*k must be at least 10000 and both endpoints
    at most limit. Returns (p/d, range of k) in increasing (d,p) order.
    Uses the explicit divisor bounds of CCXXII. Only the denominator range
    requested is covered. Remainders at opposite ends may differ.
    """
    if (any(type(i) is not int for i in (period, width, limit, max_denominator))
            or not 1 <= width <= min(7, period) or period < 2
            or not 10**4 <= limit <= 10**12 or max_denominator < 1):
        raise ValueError("Check period, width (1..7), limit (10^4..10^12) and cap")
    for d in range(1, min(max_denominator, limit//(2*period))+1):
        step = period*d
        # The log of a hit's center lies between 9 and 28.
        for p in range(8*step, 28*step+1):
            if gcd(p, d) != 1:
                continue
            z = _center(p, step)
            top = min(limit, (102*z+99)//100 + width)
            radius = _error(top, width)+6
            first = (max(10000, z-radius)+step-1)//step
            last = min(limit, z+radius)//step
            if first < last:
                yield Fraction(p, d), range(first*d, last*d+1, d)


def _fiber(candidates):
    xs = tuple(candidates)
    if (len(xs) < 2 or len(set(xs)) != len(xs)
            or any(type(x) is not int or x < 9 for x in xs)
            or len({tied(3, x) for x in xs}) != 1):
        raise ValueError("Supply distinct members of one ambiguous row-three fiber")
    return xs


def least_row(candidates, *, ties_only=False):
    """Minimum live second row on this set, checking the first tie once."""
    xs = _fiber(candidates)
    for j in range(5, min(xs)+1, 2):
        if ties_only and any(x//j % 2 for x in xs):
            continue
        if sum(3*(x//6) % j == 0 for x in xs) <= 1:
            return j
    raise AssertionError("Missing guaranteed follow-up")


class BlockMenu:
    """A test identifies each state outside its one supplied block.

    The block itself may be empty or a singleton. Test names and state
    labels must be hashable. All tests are available on the initial set.
    """

    def __init__(self, cases, blocks):
        self.frame = Frame(cases)
        if not self.frame.labels:
            raise ValueError("Expected at least one state")
        self.blocks = {}
        for name, block in blocks.items():
            group = frozenset(block)
            if not group <= self.frame.universe:
                raise ValueError("Block outside state set")
            self.blocks[name] = self.frame.C(*group)

    @classmethod
    def sieve(cls, candidates, rows):
        """Use the all-live divisibility criterion on one row-three fiber."""
        xs = _fiber(candidates)
        rows = tuple(rows)
        if (len(set(rows)) != len(rows)
                or any(type(j) is not int or not 3 <= j <= min(xs) or not j % 2
                       for j in rows)):
            raise ValueError("Expected distinct live odd rows")
        return cls(xs, {j: [x for x in xs if 3*(x//6) % j == 0] for j in rows})

    def remaining(self, names):
        """Intersection term. Every state outside it has already been identified."""
        term = self.frame.C(*self.frame.labels)
        for i in names:
            term = self.frame.meet(term, self.blocks[i])
        return term

    def plan(self, target=identity, *, costs=None, objective="worst"):
        """Return (cost, order until solved) or None. Mean uses uniform states."""
        if objective not in ("worst", "mean"):
            raise ValueError("Use worst or mean")
        if costs is None:
            costs = dict.fromkeys(self.blocks, 1)
        if (costs.keys() != self.blocks.keys()
                or any(type(v) not in (int, Fraction) or v <= 0 for v in costs.values())):
            raise ValueError("Supply one positive exact cost per test")
        price = {i: Fraction(int(v.numerator), int(v.denominator)) for i, v in costs.items()}
        labels = {x: target(x) for x in self.frame.labels}

        @cache
        def visit(group):
            if len({labels[x] for x in group}) <= 1:
                return Fraction(0), ()
            term = self.frame.C(*group)
            best = None
            for i, block in self.blocks.items():
                child = frozenset(self.frame.meet(term, block).sources)
                if child == group:
                    continue
                rest = visit(child)
                if rest is None:
                    continue
                weight = Fraction(len(child), len(group)) if objective == "mean" else 1
                cost = price[i] + weight*rest[0]
                if best is None or cost < best[0]:
                    best = cost, (i, *rest[1])
            return best

        return visit(self.frame.universe)

    def split(self, target):
        """Integer summands by test and state, or None if recovery fails.

        Use all tests in insertion order. Each summand is constant on
        the test's block. A nonempty menu can absorb any constant.
        """
        values = {x: target(x) for x in self.frame.labels}
        if not self.blocks or any(type(v) is not int for v in values.values()):
            raise ValueError("Require a nonempty menu and integer target")
        common = {values[x] for x in self.remaining(self.blocks).sources}
        if len(common) > 1:
            return None
        base = next(iter(common), 0)
        terms = {}
        pending = self.frame.C(*self.frame.labels)
        for i, block in self.blocks.items():
            isolated = (pending - block).sources
            terms[i] = {x: (values[x]-base if x in isolated else 0)
                        for x in self.frame.labels}
            pending = pending - (pending - block)
        first = terms[next(iter(terms))]
        for x in first:
            first[x] += base
        return terms


def main():
    xs = (385922344802, 385922344831, 385922345292, 385922345604)
    rows = (5, 11)
    menu = BlockMenu.sieve(xs, rows)
    print("Both rows leave:", sorted(menu.remaining(rows).sources))
    print("Joint row:", lcm(*rows))
    print("Mean plan:", menu.plan(costs={5: 5, 11: 11}, objective="mean"))
    print("Least rows (free, tied):", least_row(xs), least_row(xs, ties_only=True))


if __name__ == "__main__":
    main()
