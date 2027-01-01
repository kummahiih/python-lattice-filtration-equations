"""Replay the strongest safe selector between two supplied deletion paths.

Only orders and calibration losses enter the selector. The stored JSON curves
are numerical observations, even where an underlying refit was rational.
"""
from decimal import Decimal
from fractions import Fraction
from itertools import accumulate, permutations, product
import json
from pathlib import Path


def cover(a, b):
    """For each prefix of a, return the shortest prefix of b containing it."""
    pos = {x: j for j, x in enumerate(b, 1)}
    if len(pos) != len(b) or len(a) != len(b) or set(a) != pos.keys():
        raise ValueError("Expected two permutations of the same channels")
    return list(accumulate((pos[x] for x in a), max, initial=0))


def select(flag, score, losses):
    """Return whether to use the flag prefix at every rank, including endpoints.

    losses[i] gives (flag loss, score loss) at each interior rank i. Prefix
    containment uses running maxima of inverse positions, so both scans need
    linear time and space under constant-time channel lookup.
    """
    n = len(flag)
    sf, fs = cover(score, flag), cover(flag, score)
    good = [True] * (n + 1)
    for i in range(1, n):
        f, s = losses[i]
        if sf[i] == i and f != s:
            raise ValueError("Inconsistent losses for the same deleted set")
        good[i] = f <= s

    u, v = [False] * (n + 1), [False] * (n + 1)
    u[0] = v[n] = True
    for i in range(1, n + 1):
        u[i] = good[i] and (u[i - 1] or sf[i - 1] <= i)
    for i in range(n - 1, -1, -1):
        v[i] = good[i] and (v[i + 1] or fs[i] <= i + 1)
    return [a and b for a, b in zip(u, v)]


def exhaustive():
    """Relabel so score is the identity. Test every relative order through n=5."""
    cases = 0
    for n in range(1, 6):
        score = tuple(range(n))
        s = [set(score[:i]) for i in range(n + 1)]
        for flag in permutations(score):
            f = [set(flag[:i]) for i in range(n + 1)]
            ranks = [i for i in range(n + 1) if f[i] != s[i]]
            # Enumerate nested selectors independently of the two scans.
            nested = []
            for bits in product((False, True), repeat=n - 1):
                mask = (True, *bits, True)
                path = [f[i] if choose else s[i] for i, choose in enumerate(mask)]
                if all(a < b for a, b in zip(path, path[1:])):
                    nested.append(mask)
            for signs in product((-1, 0, 1), repeat=len(ranks)):
                delta = dict(zip(ranks, signs))
                losses = {i: (3*i + delta.get(i, 0), 3*i) for i in range(1, n)}
                safe = [mask for mask in nested if all(
                    not mask[i] or delta[i] <= 0 for i in ranks)]
                chosen = tuple(select(flag, score, losses))
                if chosen not in safe or chosen != tuple(map(any, zip(*safe))):
                    raise AssertionError((flag, losses, chosen, safe))
                cases += 1
    print(f"Exhaustive check passed for {cases} orders and comparison patterns")


def separation():
    """An exact three-channel example where the segment guard declines a gain."""
    # W=(1,1,1), H=((4,0,5),(0,3,0),(5,0,9)). Minimum determinants
    # (1,3,11,33) expose ranks 0,1,3. Refine the last block by index.
    flag = (1, 0, 2)
    singleton = (Fraction(11, 9), 3, Fraction(11, 4))
    score = tuple(sorted(range(3), key=singleton.__getitem__))
    # At rank two, retaining channel 2 leaves variance 3 + (4 - 25/9).
    # Retaining channel 1 leaves variance 4 + 9 + 2*5.
    losses = {1: (3, singleton[0]), 2: (3 + singleton[0], 4 + 9 + 2*5)}
    if score != (0, 2, 1) or select(flag, score, losses) != [True, False, True, True]:
        raise AssertionError("Unexpected three-channel decision")
    print("Three channels: rank 2 loss falls from 23 to 38/9 via S1, F2")


def report(label, orders, losses):
    flag, score = orders["flag"], orders["score"]
    chosen = select(flag, score, losses)
    different = [i for i, end in enumerate(cover(flag, score)) if end > i]
    gaps = {i: losses[i][0] - losses[i][1] for i in different}
    if any(g == 0 for g in gaps.values()):
        raise ValueError("Stored tie for distinct prefixes, check unrounded losses")
    wins = [i for i in different if gaps[i] < 0]
    used = [i for i in different if chosen[i]]
    print(f"{label}: {len(different)} distinct alternatives, flag wins {wins}, "
          f"reachable {used}, minimum absolute gap {min(map(abs, gaps.values())):.6g}")
    if used or orders["guard"] != score:
        raise AssertionError("Expected both guards to reproduce the stored score order")


def replay():
    root = Path(__file__).resolve().parent
    grouped = json.loads((root / "results.json").read_text(), parse_float=Decimal)
    for j, fit in enumerate(grouped["calibrations"]):
        # The first column is the regularized objective for this particular fit.
        losses = {i: (row["flag"]["train_by_fold"][j][0],
                      row["score"]["train_by_fold"][j][0])
                  for i, row in enumerate(grouped["budgets"])}
        report(f"Grouped fit {j+1}", fit["orders"], losses)
    scalar = json.loads((root / "scalar.json").read_text(), parse_float=Decimal)
    losses = {int(i): (row["flag"]["train"], row["score"]["train"])
              for i, row in scalar["rows"].items()}
    report("Scalar fit", scalar, losses)


if __name__ == "__main__":
    exhaustive()
    separation()
    replay()
