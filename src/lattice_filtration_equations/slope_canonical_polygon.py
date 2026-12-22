"""XLI: exact comparison of polygon, scores and dual threshold incidence."""

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_rational
from itertools import accumulate, groupby

from category_equations import from_operator
from .semantics import context_equal


@dataclass(frozen=True)
class PolygonSlice:
    slopes: tuple
    polygon: tuple
    vertices: tuple
    support_ranks: tuple
    dual_closed: tuple
    dual_strict: tuple


def polygon_slice(slopes, thresholds):
    """Given nonincreasing successive slopes, check their finite cut relations.

    Slopes are already supplied; they can be rational degree units.
    The input is not a lattice or a proof that a polygon is canonical.
    """
    slopes, thresholds = tuple(map(native_rational, slopes)), tuple(map(native_rational, thresholds))
    if not slopes or not all(type(x) in (int, Fraction) for x in slopes + thresholds):
        raise ValueError("Expected nonempty exact slopes and exact thresholds")
    if any(a < b for a, b in zip(slopes, slopes[1:])):
        raise ValueError("Expected nonincreasing slopes")
    r = len(slopes)
    p = tuple(accumulate(slopes, initial=0))
    vertices = (0, *accumulate(sum(1 for _ in block) for _, block in groupby(slopes)))
    if not thresholds:
        return PolygonSlice(slopes, p, vertices, (), (), ())

    _, O, C = from_operator(lambda a, b: None)
    rows = tuple(f"t:{i}" for i in range(len(thresholds)))
    cols = tuple(f"i:{j}" for j in range(r))

    def rect(a, b):
        return O * (C(*a) * C(*b)) * O

    def relation(pred):
        combined = C()
        for row, t in zip(rows, thresholds):
            kept = tuple(col for col, slope in zip(cols, slopes) if pred(slope, t))
            if kept:
                combined = combined + rect((row,), kept)
        return combined

    # In the original rank-slot coordinates find the complement, then
    # read its ends in reverse order to move to dual rank-slot coordinates.
    full = rect(rows, cols)
    closed, strict = relation(lambda s, t: s >= t), relation(lambda s, t: s > t)
    dual_strict = full - closed
    dual_closed = full - strict
    if not (context_equal(dual_strict, relation(lambda s, t: -s > -t)) and
            context_equal(dual_closed, relation(lambda s, t: -s >= -t))):
        raise ArithmeticError("Complement and endpoint exchange failed")

    def read(relation, reverse=False):
        pos = {k: (r-1-j if reverse else j) for j, k in enumerate(cols)}
        by_row = {row: [] for row in rows}
        for e in relation.operations:
            by_row[e.source].append(pos[e.sink])
        return tuple(tuple(sorted(by_row[row])) for row in rows)

    supports = []
    for t, indices in zip(thresholds, read(closed)):
        scores = tuple(y-t*j for j, y in enumerate(p))
        best = max(scores)
        ranks = tuple(j for j, score in enumerate(scores) if score == best)
        if ranks[-1] != len(indices) or ranks[-1] not in vertices:
            raise ArithmeticError("Right endpoint is not the closed cut")
        supports.append(ranks)
    return PolygonSlice(slopes, p, vertices, tuple(supports),
                        read(dual_closed, reverse=True), read(dual_strict, reverse=True))


def main():
    report = polygon_slice((0, -2, -2), (-2, -1, 0))
    print("Polygon:", report.polygon, "vertex ranks:", report.vertices)
    print("Supporting rank sets:", report.support_ranks)
    print("Dual closed versus strict cuts:", report.dual_closed, report.dual_strict)


if __name__ == "__main__":
    main()
