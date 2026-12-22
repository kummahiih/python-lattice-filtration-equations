"""XXXVI: exact checks of a supplied polygon certificate (Lemma 10.11)."""

from fractions import Fraction
from ._rational import native_rational
from itertools import accumulate
from math import prod

from category_equations import from_operator
from .semantics import context_equal
from .slope_finiteness import scan_planes
from .transformations import Lattice


def _positive_exact(value):
    return type(value) in (int, Fraction) and value > 0


def failed_concavity(values):
    """Interior ranks where negative half-log of the profile is not concave."""
    values = tuple(map(native_rational, values))
    if not values or not all(_positive_exact(v) for v in values):
        raise ValueError("Expected positive exact squared-covolume values")
    return tuple(g for g in range(1, len(values) - 1)
                 if values[g]**2 > values[g-1]*values[g+1])


def strict_local(value, left, right):
    """Check only the strict comparison, with no global guarantee."""
    value, left, right = map(native_rational, (value, left, right))
    if not all(_positive_exact(v) for v in (value, left, right)):
        raise ValueError("Expected positive exact squared-covolume values")
    return value**2 < left*right


def certify_candidates(rank_minima, cap, candidates):
    """Filter a finite list given true minima and genuine saturated candidates.

    Each candidate is (interior rank, squared covolume). This checks the
    supplied numbers; it cannot establish that the minima are global or
    that candidates are realized by saturated sublattices.
    """
    minima, cap, candidates = tuple(map(native_rational, rank_minima)), tuple(map(native_rational, cap)), tuple((g, native_rational(v)) for g, v in candidates)
    if len(minima) != len(cap) or not minima or minima[0] != 1:
        raise ValueError("Expected aligned profiles with rank-zero minimum 1")
    failed_concavity(minima)  # validate exact inputs, not concavity of minima
    if failed_concavity(cap):
        raise ValueError("Degree cap is not concave")
    if any(v > m for v, m in zip(cap, minima)):
        raise ValueError("Degree cap is not a majorant")
    for g, value in candidates:
        if type(g) is not int or not 0 < g < len(cap)-1:
            raise ValueError("Expected an interior rank")
        if not _positive_exact(value) or value < minima[g]:
            raise ValueError("Candidate contradicts supplied rank minimum")

    if not candidates:
        return ()

    # Subtract rank-grouped off-stencil rectangles from the full
    # candidate/cap rectangle; independently check a direct stencil.
    _, O, C = from_operator(lambda a, b: None)
    labels = tuple(f"W:{i}" for i in range(len(candidates)))
    ends = tuple(f"u:{i}" for i in range(len(cap)))

    def rect(rows, cols):
        return O * (C(*rows) * C(*cols)) * O

    omitted = C()
    for g in range(1, len(cap) - 1):
        row = tuple(a for a, (h, _) in zip(labels, candidates) if h == g)
        if row:
            omitted = omitted + rect(row, tuple(end for j, end in enumerate(ends)
                                                if j not in (g - 1, g + 1)))
    routed = rect(labels, ends) - omitted
    direct = C()
    for a, (g, _) in zip(labels, candidates):
        direct = direct + rect((a,), (ends[g - 1], ends[g + 1]))
    if not context_equal(routed, direct):
        raise ArithmeticError("Candidate/neighbor routing changed a port")

    neighbors = {a: set() for a in labels}
    for edge in routed.operations:
        neighbors[edge.source].add(edge.sink)
    cap_value = dict(zip(ends, cap))
    return tuple(i for i, (a, (_, value)) in enumerate(zip(labels, candidates))
                 if value**2 < prod(cap_value[end] for end in neighbors[a]))


def orthogonal_rank_minima(diagonal):
    """Cauchy–Binet lower bound, attained at the shortest coordinate spans."""
    diagonal = tuple(map(native_rational, diagonal))
    if not all(_positive_exact(x) for x in diagonal):
        raise ValueError("Expected positive exact diagonal")
    return (1, *accumulate(sorted(diagonal), lambda a, b: a*b))


A2_PAIR_GRAM = ((2, 1, 0, 0), (1, 2, 0, 0),
                (0, 0, 2, 1), (0, 0, 1, 2))


def a2_pair_controls():
    """Independently check the two tied rank-two planes at squared height 3."""
    planes = scan_planes(A2_PAIR_GRAM, 3).planes
    full = Lattice("A2 pair", A2_PAIR_GRAM).det_squared
    # Rank 1: even positive norms and a basis vector of norm squared 2.
    # Rank 3: the dual block has form (2/3)*(x²-xy+y²).
    minima = (1, 2, 3, full*Fraction(2, 3), full)
    return minima, planes


def main():
    diagonal = orthogonal_rank_minima((1, 1, 4, 4))
    print("Orthogonal profile:", diagonal)
    print("Certified input indices:", certify_candidates(diagonal, diagonal,
                                                           ((2, 1), (2, 4), (1, 1))))
    minima, planes = a2_pair_controls()
    print("A2 pair: rank-two attaining planes:", planes)
    print("False signal with nonconcave cap:", strict_local(minima[2], minima[1], minima[3]))
    print("Failed concavity ranks:", failed_concavity(minima))


if __name__ == "__main__":
    main()
