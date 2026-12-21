"""CCII. Bounded inverse of half-up rounding for marked diagonal experiments."""
from collections.abc import Iterator
from fractions import Fraction

from .categorical_foundations import Frame
from .filtration_words import _chain
from .population_counts import PopulationCounts, _block_length_squared


def _tick(p, scale):
    if type(p) not in (int, Fraction):
        raise ValueError("Supply the displayed roots as integers or fractions")
    t, remainder = divmod(int(p.numerator) * scale, int(p.denominator))
    if remainder or not 0 <= t <= scale:
        raise ValueError("A displayed probability must be on the grid in [0, 1]")
    return t


def _heights(bounds, widths, population, exhaustive):
    """Enumerate strictly increasing block counts in lexicographic order."""
    # The least possible suffix cost rules out whole branches. In particular
    # the forward greedy choice is feasible iff any slack solution exists.
    low, high = [], []
    floor = 0
    for lo, hi in bounds:
        h = max(lo, floor)
        if h > hi:
            return
        low.append(h)
        high.append(hi)
        floor = h + 1

    n = len(widths)
    least = [0] * (n + 1)
    most = [0] * (n + 1)
    for i in reversed(range(n)):
        if i + 1 < n:
            high[i] = min(high[i], high[i+1] - 1)
        least[i] = least[i+1] + widths[i] * low[i]
        most[i] = most[i+1] + widths[i] * high[i]

    # Keep one iterator per open block. No Cartesian product or ticket table.
    def choices(i, remaining):
        start = max(low[i], heights[-1] + 1) if i else low[i]
        if exhaustive:
            needed = remaining - most[i+1]
            start = max(start, (needed + widths[i] - 1) // widths[i])
        end = min(high[i], (remaining - least[i+1]) // widths[i])
        return iter(range(start, end + 1))

    heights = []
    remaining = population
    stack = [choices(0, remaining)]
    while stack:
        i = len(heights)
        h = next(stack[-1], None)
        if h is None:
            stack.pop()
            if heights:
                remaining += widths[i-1] * heights.pop()
        elif i + 1 == n:
            # At the last block the two budget bounds enforce exact fill
            # when requested, even if the remaining budget is indivisible.
            yield (*heights, h)
        else:
            heights.append(h)
            remaining -= widths[i] * h
            stack.append(choices(i + 1, remaining))


def recover_rounded(frame: Frame, stages, rounded_roots, *, max_population: int,
                    scale: int = 100, exhaustive=False, quotient=None) -> Iterator[PopulationCounts]:
    """Yield every experiment by population, then by increasing block heights.

    Each reported root is a probability t/scale in frame order, given as
    an int or Fraction. Round to the nearest grid point, breaking ties up.
    The optional pair (label, squared quotient covolume) measures one block.
    Malformed inputs raise ValueError. Inconsistent readings give no rows.
    """
    stages = _chain(frame, stages)
    if type(scale) is not int or scale < 1:
        raise ValueError("Scale must be a positive integer")
    if type(max_population) is not int or max_population < 1:
        raise ValueError("Population bound must be a positive integer")
    if type(exhaustive) is not bool:
        raise ValueError("exhaustive must be a boolean")
    ticks = tuple(_tick(p, scale) for p in rounded_roots)
    if len(ticks) != len(frame.labels):
        raise ValueError("Supply one displayed root per label in frame order")

    blocks = [b - a for a, b in zip(stages, stages[1:])]
    widths = [len(block) for block in blocks]
    index = {v: i for i, block in enumerate(blocks) for v in block}
    order = [index[v] for v in frame.labels]
    measured = None
    if quotient is not None:
        try:
            label, q = quotient
            measured = index[label]
        except (TypeError, ValueError, KeyError) as exc:
            raise ValueError("Supply a frame label and its squared quotient covolume") from exc
        count = _block_length_squared(q, widths[measured]) - 1

    by_label = dict(zip(frame.labels, ticks))
    readings = [by_label[next(iter(block))] for block in blocks]
    if any(readings[i] != t for i, t in zip(order, ticks)) or readings != sorted(readings):
        return

    d = 2 * scale
    for m in range(1, max_population + 1):
        # The lower tie is included. Subtract one before dividing at
        # the upper tie because all quantities here are integers.
        bounds = [((max(0, 2*t-1) * m + d-1) // d, ((2*t+1) * m - 1) // d)
                  for t in readings]
        if measured is not None:
            lo, hi = bounds[measured]
            if not lo <= count <= hi:
                continue
            bounds[measured] = count, count
        for heights in _heights(bounds, widths, m, exhaustive):
            weights = tuple(h - prev for h, prev in zip(heights, (0,) + heights))
            yield PopulationCounts(m, tuple(heights[i] for i in order), weights)


def main():
    frame = Frame("ab")
    for q in (None, ("a", 9)):
        rows = recover_rounded(frame, ("", "ab"), (Fraction("0.04"),) * 2,
                               max_population=50, quotient=q)
        print("Quotient", q)
        for row in rows:
            print(row.population, row.counts, row.unlabelled)


if __name__ == "__main__":
    main()
