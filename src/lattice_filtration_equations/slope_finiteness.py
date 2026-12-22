"""XXXV: finite exterior-height certificates for primitive planes in Z^4."""
from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_rational
from itertools import combinations, product
from math import gcd, isqrt, prod

from category_equations import from_operator
from .degree_products import compound_gram
from .dual_examples import inverse
from .semantics import context_equal
from .transformations import Lattice


@dataclass(frozen=True)
class HeightScan:
    coordinate_bounds: tuple
    bounded_vectors: tuple
    primitive_vectors: tuple
    planes: tuple


def _plane_relation(p):
    # Coordinates are (01, 02, 03, 12, 13, 23).
    a, b, c, d, e, f = p
    return a*f - b*e + c*d == 0


def _filter_planes(candidates, primitive, decomposable):
    """Compute the meet of two independently supplied predicate rows."""
    _, O, C = from_operator(lambda a, b: None)
    tests = ("primitive", "decomposable")

    def row(test, cols):
        return O * (C(test) * C(*cols)) * O

    rectangles = O * (C(*tests) * C(*candidates)) * O
    kept, missing = C(), C()
    for test, admissible in zip(tests, (primitive, decomposable)):
        kept = kept + row(test, (v for v in candidates if v in admissible))
        missing = missing + row(test, (v for v in candidates if v not in admissible))
    cap = rectangles - missing
    if not context_equal(cap, kept):
        raise ArithmeticError("Frozen graph filter is inconsistent")
    counts = dict.fromkeys(candidates, 0)
    for edge in cap.operations:
        counts[edge.sink] += 1
    answer = tuple(v for v in candidates if counts[v] == len(tests))
    if set(answer) != primitive & decomposable:
        raise ArithmeticError("Frozen graph filter lost a required predicate")
    return answer


def scan_planes(gram, height_sq, *, max_box_points=250_000):
    """Exhaust an exact exterior box, with one sign per nonzero wedge.

    The arithmetic returns all primitive decomposable vectors of squared
    height at most the exact bound, i.e. all saturated rank-two planes.
    This controlled example does not solve general lattice enumeration.
    """
    M = Lattice("M", gram)
    if M.rank != 4:
        raise ValueError("This Pluecker checker requires rank four")
    height_sq = native_rational(height_sq)
    if type(height_sq) not in (int, Fraction) or height_sq < 0:
        raise ValueError("Expected a nonnegative exact squared height")
    if type(max_box_points) is not int or max_box_points < 1:
        raise ValueError("Expected a positive box budget")
    H = compound_gram(M.gram, combinations(range(4), 2))
    Hinv = inverse(H)
    limits = tuple(isqrt(int(height_sq*Hinv[i][i])) for i in range(len(H)))
    if prod(2*d+1 for d in limits) > max_box_points:
        raise ValueError("Exact coordinate box exceeds the example budget")
    short = []
    for p in product(*(range(-d, d+1) for d in limits)):
        if next((x for x in p if x), 0) <= 0:
            continue
        nonzero = tuple(i for i, a in enumerate(p) if a)
        if sum(p[i]*H[i][j]*p[j] for i in nonzero for j in nonzero) <= height_sq:
            short.append(p)
    primitive = {p for p in short if gcd(*p) == 1}
    decomposable = {p for p in short if _plane_relation(p)}

    # use disjoint and stable string labels, never coerce a tuple to a term
    labels = tuple(f"w:{i}" for i in range(len(short)))
    lookup = dict(zip(labels, short))
    plane_labels = _filter_planes(labels, {a for a in labels if lookup[a] in primitive},
                                  {a for a in labels if lookup[a] in decomposable})
    return HeightScan(limits, tuple(short), tuple(p for p in short if p in primitive),
                      tuple(lookup[a] for a in plane_labels))


UNIT_GRAM = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))


def main():
    report = scan_planes(UNIT_GRAM, 2)
    print("short exterior vectors:", len(report.bounded_vectors))
    print("saturated rank-two planes:", len(report.planes))


if __name__ == "__main__":
    main()
