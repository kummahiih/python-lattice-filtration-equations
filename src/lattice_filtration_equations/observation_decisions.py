"""CCXXII. Second rows and exact finite decision trees.

Each test maps a state to a nonempty finite iterable of possible answers.
All answer sequences compatible with a single state are allowed. Use
singleton iterables for deterministic tests. States, answers, targets
and names must be hashable. Intended for small residual problems.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt

from .categorical_foundations import Frame
from .cutoff_recovery import identity
from .tied_roots import pair, queries, recover


def row_three_fibers(limit):
    """Complete ambiguous fibers on N >= 9 with least candidate <= limit.

    The CCXXI ratio bound caps the *other* endpoint too. Use its reduced
    denominator filter to avoid storing every singleton. Linear sieve
    storage and O(limit log limit) divisor visits.
    """
    if type(limit) is not int or limit < 9:
        raise ValueError("Expected an integer limit >= 9")
    stop = 3*limit//2 + 2
    increments = [0]*(stop+1)
    for d in range(2, stop+1):
        for m in range(d, stop+1, d):
            increments[m] += 1
    groups = defaultdict(list)
    edges = 0
    for x in range(2, stop+1):
        edges += increments[x]
        k, r = divmod(x, 6)
        if x < 9 or r >= 3:
            continue
        g = gcd(k, edges)
        d = k//g
        if x >= 961 and 3*d > 4*isqrt(x):
            continue
        groups[edges//g, d].append(x)
    return [tuple(xs) for xs in groups.values() if len(xs) > 1 and xs[0] <= limit]


def least_second(xs, ties_only=False):
    """First sufficient live odd row on a specified ambiguous row-3 fiber."""
    xs = tuple(xs)
    if len(xs) < 2 or any(type(x) is not int or x < 9 for x in xs):
        raise ValueError("Supply at least two candidates from cutoff 9")
    return next(j for width, j in queries(3, xs, ties_only) if width == 1)


def _exact(value):
    if type(value) not in (int, Fraction):
        raise ValueError("Expected an integer or Fraction")
    return Fraction(int(value.numerator), int(value.denominator))


def quantized(j, x, scale, phase=Fraction(1, 2), radius=0):
    """Possible tick pairs floor(scale*p + phase + e), |e| <= radius.

    The two errors are independent choices in ticks, with no clipping.
    The default is deterministic rounding halfway up.
    """
    phase, radius = _exact(phase), _exact(radius)
    if type(scale) is not int or scale < 1 or not 0 <= phase < 1 or radius < 0:
        raise ValueError("Expected scale >= 1, 0 <= phase < 1 and radius >= 0")

    def ticks(p):
        t = scale*p + phase
        return range((t-radius)//1, (t+radius)//1 + 1)

    return tuple(product(*(ticks(p) for p in pair(j, x))))


@dataclass(frozen=True)
class Answer:
    value: object
    cost = Fraction(0)


@dataclass(frozen=True)
class Ask:
    test: object
    branches: dict
    cost: Fraction


def optimal(cases, tests, target=identity, *, costs=None, objective="worst"):
    """Build a least-cost tree, or return None for an impossible target.

    Optimize worst cost, or uniform mean cost for deterministic tests.
    Supply a positive exact cost per test (default one). Ties go to the
    first test in insertion order. Up to 2**len(cases) subsets are visited.
    """
    frame = Frame(cases)
    if not frame.labels or objective not in ("worst", "mean"):
        raise ValueError("Supply states and choose 'worst' or 'mean'")
    if costs is None:
        costs = dict.fromkeys(tests, 1)
    price = {i: _exact(c) for i, c in costs.items()}
    if price.keys() != tests.keys() or any(c <= 0 for c in price.values()):
        raise ValueError("Supply a positive cost per test")

    def term(groups):
        return {key: frame.C(*xs) for key, xs in groups.items()}

    targets = {x: target(x) for x in frame.labels}
    classes = defaultdict(list)
    for x, label in targets.items():
        classes[label].append(x)
    blocks = term(classes)
    masks = {}
    for i, test in tests.items():
        groups = defaultdict(list)
        for x in frame.labels:
            outcomes = dict.fromkeys(test(x))
            if not outcomes or (objective == "mean" and len(outcomes) != 1):
                raise ValueError("Need answers, exactly one for a mean cost")
            for a in outcomes:
                groups[a].append(x)
        masks[i] = term(groups)

    @cache
    def solve(states):
        active = frame.C(*states)
        label = targets[next(iter(states))]
        if active - blocks[label] == frame.bottom:
            return Answer(label)
        best = None
        for i, parts in masks.items():
            branches = {}
            total = Fraction(0)
            for a, mask in parts.items():
                child = frozenset(frame.meet(active, mask).sources)
                if not child:
                    continue
                # A possible answer that retains every state dominates
                # this test in the worst case. Its subtree alone suffices.
                if child == states:
                    break
                plan = solve(child)
                if plan is None:
                    break
                branches[a] = plan
                if objective == "worst":
                    total = max(total, plan.cost)
                else:
                    total += len(child)*plan.cost/len(states)
            else:
                cost = price[i] + total
                if best is None or cost < best.cost:
                    best = Ask(i, branches, cost)
        return best

    return solve(frame.universe)


def main():
    for xs in row_three_fibers(60_000):
        print(xs, "least row", least_second(xs), "least tied row", least_second(xs, True))
    triple = recover(3, Fraction(1, 120))
    tests = {"nearest": lambda x: quantized(15, x, 2**19),
             "down": lambda x: quantized(15, x, 2**19, 0),
             "row 5": lambda x: quantized(5, x, 2**19)}
    costs = {"nearest": 1, "down": 1, "row 5": Fraction(7, 4)}
    for objective in ("worst", "mean"):
        tree = optimal(triple, tests, costs=costs, objective=objective)
        print(objective, tree.cost, "first", tree.test)


if __name__ == "__main__":
    main()
