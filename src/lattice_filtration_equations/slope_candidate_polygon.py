"""XXXVII: exact finite candidate polygons in supplied rational degree units."""

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_fraction, native_rational

from category_equations import from_operator
from .semantics import context_equal


@dataclass(frozen=True)
class CandidatePolygon:
    values: tuple
    # (rank, tuple of input indices attaining this strict vertex or endpoint)
    witnesses: tuple


def _exact(value):
    return type(value) in (int, Fraction)


def _points(rank, candidates):
    if type(rank) is not int or rank < 1:
        raise ValueError("Expected a positive ambient rank")
    candidates = tuple(candidates)
    if any(type(g) is not int or not 0 <= g <= rank or not _exact(d)
           for g, d in candidates):
        raise ValueError("Expected in-range ranks and exact degrees")
    candidates = tuple((g, native_fraction(d)) for g, d in candidates)
    if (0, 0) not in candidates or not any(g == rank for g, _ in candidates):
        raise ValueError("Candidate set must include both endpoints")
    if len({d for g, d in candidates if g == rank}) != 1 or any(
            g == 0 and d != 0 for g, d in candidates):
        raise ValueError("Inconsistent endpoint degrees")
    return candidates


def _slope(a, b):
    return (b[1] - a[1])/(b[0] - a[0])


def candidate_polygon(rank, candidates):
    """Least concave majorant, keeping all witnesses at each vertex."""
    points = _points(rank, candidates)
    best = {}
    for g, d in points:
        best[g] = max(d, best.get(g, d))
    hull = []
    for p in sorted(best.items()):
        while len(hull) >= 2 and _slope(hull[-2], hull[-1]) <= _slope(hull[-1], p):
            hull.pop()
        hull.append(p)
    value = [best[0]]
    for a, b in zip(hull, hull[1:]):
        value.extend(a[1] + (j - a[0])*_slope(a, b) for j in range(a[0]+1, b[0]+1))

    # From a frozen vertex/candidate rectangle remove precisely those
    # entries not incident to a genuine attaining candidate.
    _, O, C = from_operator(lambda a, b: None)
    slots = tuple(f"g:{g}" for g, _ in hull)
    ids = tuple(f"W:{i}" for i in range(len(points)))
    def rect(src, dst):
        return O * (C(*src) * C(*dst)) * O

    bad, direct = C(), C()
    for slot, p in zip(slots, hull):
        yes = tuple(a for a, q in zip(ids, points) if p == q)
        no = tuple(a for a, q in zip(ids, points) if p != q)
        direct = direct + rect((slot,), yes)
        if no:
            bad = bad + rect((slot,), no)
    residual = rect(slots, ids) - bad
    if not context_equal(residual, direct):
        raise ArithmeticError("Vertex witnesses lost their candidate identities")
    membership = {(e.source, e.sink) for e in residual.operations}
    witnesses = tuple((g, tuple(i for i, a in enumerate(ids) if (slot, a) in membership))
                      for slot, (g, _) in zip(slots, hull))
    return CandidatePolygon(tuple(value), witnesses)


def recover_large_gap(polygon, candidates, error):
    """Return rank/input-index pairs under a *supplied true* polygon.

    This finite checker does not verify that the input points are actual
    saturated submodules or that the supplied polygon is canonical.
    """
    true = tuple(map(native_rational, polygon))
    error = native_rational(error)
    if len(true) < 2 or not all(_exact(x) for x in true) or not _exact(error) or error < 0:
        raise ValueError("Expected exact polygon and nonnegative error")
    rank = len(true) - 1
    if any(2*true[g] < true[g-1] + true[g+1] for g in range(1, rank)):
        raise ValueError("Supplied true polygon is not concave")
    points = _points(rank, candidates)
    cap = candidate_polygon(rank, points)
    if true[0] != cap.values[0] or true[-1] != cap.values[-1] or any(
            not q <= p <= q + error for q, p in zip(cap.values, true)):
        raise ValueError("Candidate polygon does not satisfy the error bound")
    witness = dict(cap.witnesses)
    recovered = []
    for g in range(1, rank):
        neighbors = true[g-1] + true[g+1]
        if 2*true[g] - neighbors > 2*error:
            at_vertex = witness.get(g, ())
            if not at_vertex or 2*cap.values[g] <= neighbors:
                raise ArithmeticError("Strict error bound failed to force a candidate")
            # With truthful inputs, distinct saturated modules cannot both
            # pass the strict criterion at this rank. Repeated input indices
            # are kept instead of conflating equal coordinates with identity.
            recovered.extend((g, i) for i in at_vertex)
    return tuple(recovered)


def main():
    points = ((0, 0), (1, 0), (3, -10))
    print("Candidate polygon:", tuple(map(str, candidate_polygon(3, points).values)))
    print("Strictly recovered (rank, index):", recover_large_gap((0, 0, -4, -10), points, 1))
    print("Rank 2 has gap exactly twice the error and is missing.")


if __name__ == "__main__":
    main()
