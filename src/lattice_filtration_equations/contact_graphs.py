"""CLXXXVII. Contact graphs and canonical filtrations of three marked shells.

Coordinates are reconstructed offline from Chung, Du and Wesley, §6.3
of arXiv:2608.23691v2. See doc/contact-graphs.md for the pinned data,
the parent-lattice argument and the scope of the symmetry certificates.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_fraction, native_rational
from hashlib import sha256
from itertools import combinations, product

from .dual_examples import RationalStage, determinant
from .equations import filtration_equations
from .transformations import Lattice

Row = tuple[int, ...]
Point = tuple[Row, Row]  # (P,Q) denotes (P + sqrt(2) Q) / 6 in R^11.

# Hash of sorted rows P || Q, one byte per entry after adding 128.
POINT_HASHES = (
    "2fdc27bafb0771f7ff0960e0ef55a030715e9c2a62cded3e796e0de0f92d0a87",
    "ec7b61a5aa3c488e91247ad05fd9014b16d0b1bd8d5919ae4a79df3733d1b3c2",
    "e669c847d7dcca305decf85b13cba06bd8fd1edb66be1ce57b501868134b2b85",
)


def _validate_case(case: int) -> None:
    if type(case) is not int:
        raise TypeError("Expected an integer construction number")
    if case not in (1, 2, 3):
        raise ValueError("Expected construction 1, 2 or 3")


def _parameter(case: int, s: int | Fraction) -> Fraction:
    _validate_case(case)
    if type(s) not in (int, Fraction):
        raise TypeError("Use an integer or Fraction for the metric parameter")
    s = native_rational(s)
    if s*s >= 2:
        raise ValueError("The parent metric requires s² < 2")
    return native_fraction(s)


def _check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _dot(a: Row, b: Row) -> int:
    return sum(x * y for x, y in zip(a, b, strict=True))


def lifted_rows(case: int) -> frozenset[Row]:
    """Generate integral lifts. A support word uses hexadecimal indices from 0."""
    _validate_case(case)
    n = 14 if case == 1 else 12
    rows = set()

    def add(words: str, *, size: int = 1, fixed8: int = 0, opposite: bool = False):
        for word in words.split():
            support = [int(c, 16) for c in word]
            for signs in product((-size, size), repeat=len(support)):
                v = [0] * n
                for j, sign in zip(support, signs, strict=True):
                    v[j] = sign
                if fixed8 and v[8] != fixed8:
                    continue
                if opposite and v[6] != -v[8]:
                    continue
                rows.add(tuple(v))

    # The common 368 rows and a 128-row completion.
    add("0 2 3 4 5 7 9 A", size=2)
    add("012A 0149 0157 0237 0246 034A 0359 056A 0679 1239 1245 "
        "1347 135A 179A 2356 247A 2579 269A 3469 367A 4567 459A")
    add("0258 0478 089A 238A 2489 3458 3789 578A", fixed8=-1 if case == 3 else 0)
    if case == 3:
        add("0289 0458 078A 2348 258A 3578 389A 4789", fixed8=1)
    _check(len(rows) == 496, "Unexpected core size")

    # The 108-row extension. The extra coordinates in case 1 have weight 2.
    if case == 1:
        for j in "BCD":
            add(" ".join(pair + j for pair in ("03", "27", "4A", "59")))
        add("BC BD CD")
    else:
        add("1 B", size=2)
        add("013B 127B 14AB 159B")
        add("0368 168B 2678 468A 5689", opposite=True)
    _check(len(rows) == 604, "Unexpected set size")
    return frozenset(rows)


def frame(case: int) -> tuple[Row, ...]:
    """Columns of the map from the extra coordinates to Q."""
    _validate_case(case)
    triples = ((4, -4, 2), (2, 4, 4), (-4, -2, 4)) if case == 1 else ((0, 3, 3),)
    return tuple((0, a, 0, 0, 0, 0, b, 0, c, 0, 0) for a, b, c in triples)


def project(row: Row, columns: tuple[Row, ...]) -> Point:
    """Map a lift to (P, Q) with physical coordinates (P + √2 Q)/6."""
    p = tuple(6 * t for t in row[:11])
    q = tuple(_dot(row[11:], col) for col in zip(*columns, strict=True))
    return p, q


def _binary_rank(rows: list[int]) -> int:
    """Gaussian elimination of bit masks over the field of two elements."""
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def check_generation(rows: frozenset[Row], case: int) -> int:
    """Prove that the differences generate the entire indicated parity lattice."""
    _validate_case(case)
    n = 14 if case == 1 else 12
    d = 11 if case == 1 else 12
    _check(bool(rows) and all(len(x) == n and all(type(t) is int for t in x)
                              and sum(x[:d]) % 2 == 0 for x in rows), "Parity or dimension")
    # Find differences 2e_j. In case 3 one coordinate needs a second step.
    missing = [j for j in range(n)
               if not any(x[:j] + (x[j] + 2,) + x[j + 1:] in rows for x in rows)]
    origin = min(rows)
    _check(len(missing) <= 1, "Too few coordinate differences")
    if missing:
        j = missing[0]
        # Twice this difference minus known multiples of 2e_i gives +/-2e_j.
        _check(any(abs(x[j] - origin[j]) == 1 for x in rows), "Missing axis")
    # Now 2 Z^n is contained in the span. Only a binary rank test remains.
    masks = [sum(((v - u) % 2) << j
                 for j, (v, u) in enumerate(zip(x, origin, strict=True))) for x in rows]
    _check(_binary_rank(masks) == n - 1, "Insufficient parity span")
    return n


def gram(x: Point, y: Point) -> tuple[int, int]:
    """Return A,B such that 36 <x,y> = A + B sqrt(2)."""
    p, q = x
    r, s = y
    return _dot(p, r) + 2 * _dot(q, s), _dot(p, s) + _dot(q, r)


def both_embeddings(a: int, b: int) -> bool:
    """Check a +/- b sqrt(2) <= 72. Check the sign before squaring."""
    if type(a) is not int or type(b) is not int:
        raise TypeError("Expected integer coefficients of the scaled product")
    return a <= 72 and (72 - a) ** 2 >= 2 * b * b


@dataclass(frozen=True)
class ContactGraph:
    """Edges are unordered pairs of indices into lexicographically sorted lifts."""

    vertices: tuple[Row, ...]
    edges: frozenset[tuple[int, int]]
    antipodes: int


def contact_graph(case: int, s: int | Fraction = 0) -> ContactGraph:
    """Build the marked graph and compare every edge to both real embeddings."""
    s = _parameter(case, s)
    rows = lifted_rows(case)
    check_generation(rows, case)
    vertices = tuple(sorted(rows))
    cols = frame(case)
    points = tuple(project(x, cols) for x in vertices)
    # The source records the two coefficient arrays with denominator six.
    # Sort their concatenations to remove the source's row order.
    payload = b"".join(sorted(bytes(t + 128 for t in p + q) for p, q in points))
    _check(sha256(payload).hexdigest() == POINT_HASHES[case - 1], "Coordinate mismatch")
    _check(all(gram(x, x) == (144, 0) for x in points), "Squared norm must be 4")
    num, den = s.numerator, s.denominator
    edges = set()
    antipodes = 0
    for i, j in combinations(range(len(points)), 2):
        a, b = gram(points[i], points[j])
        _check(both_embeddings(a, b), "Kissing inequality failed")
        value = den*a + num*b
        _check(value <= 72*den, "Overlap under deformation")
        contact = value == 72*den
        _check(contact == ((a, b) == (72, 0)), "Contact changed under deformation")
        if contact:
            edges.add((i, j))
        antipodes += value == -144*den
    return ContactGraph(vertices, frozenset(edges), antipodes)


@dataclass(frozen=True)
class ParentProfile:
    """The basis rows are ambient lifts. Stage coordinates refer to that basis."""

    parent: Lattice
    basis: tuple[Row, ...]
    stages: tuple[RationalStage, ...]

    @property
    def ranks(self) -> tuple[int, ...]:
        return tuple(stage.rank for stage in self.stages)

    @property
    def squared_covolumes(self) -> tuple[Fraction, ...]:
        return tuple(stage.det_squared for stage in self.stages)


def _even_basis(axes: tuple[Row, ...]) -> tuple[Row, ...]:
    """Twice the first axis followed by its sums with the other axes."""
    return tuple(tuple(a+b for a, b in zip(axes[0], row)) for row in axes)


def _adapted_basis(case: int) -> tuple[Row, ...]:
    n = 14 if case == 1 else 12
    e = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    if case == 1:
        return _even_basis(e[:11]) + e[11:]
    # Use the same basis for both metrics. At 4/3 the first plane splits off.
    u = tuple(x-y for x, y in zip(e[6], e[11]))
    v = tuple(x-y for x, y in zip(e[8], e[11]))
    h = tuple(x+y for x, y in zip(u, e[8]))
    other = tuple(e[i] for i in range(11) if i not in (6, 8))
    return (u, v) + _even_basis(other + (h,))


def canonical_profile(case: int, s: int | Fraction = 0) -> ParentProfile:
    """Specialized flags at trace and at the proved D12 splitting only.

    The chapter proves semistability by symmetry. Here we verify the integral
    basis, the precise Gram blocks, their determinants and the slope order.
    """
    s = _parameter(case, s)
    if s and (case == 1 or s != Fraction(4, 3)):
        raise ValueError("No canonical profile established for this parameter")
    check_generation(lifted_rows(case), case)
    basis = _adapted_basis(case)
    d = 11 if case == 1 else 12
    _check(all(sum(x[:d]) % 2 == 0 for x in basis) and abs(determinant(basis)) == 2,
           "The proposed basis must span the full parity lattice")
    cols = frame(case)
    points = tuple(project(x, cols) for x in basis)

    def entry(x, y):
        a, b = gram(x, y)
        return (a + s*b) / 36

    g = tuple(tuple(entry(x, y) for y in points) for x in points)
    name = "D11 + A1^3" if case == 1 else "D12"
    parent = Lattice(f"marked parent {name} at {s}", g)
    if not s:
        # Standard parity lattice, with the last three axes weighted in case 1.
        expected = tuple(tuple(_dot(x, y) + _dot(x[d:], y[d:]) for y in basis)
                         for x in basis)
        _check(g == expected, "Unexpected trace metric")
        cut = 11 if case == 1 else None
    else:
        cut = 2
        # The quotient basis is 2e1, e1+e2, ..., e1+e9, e1+h.
        # Its last coordinate has weight 1/3. Only the two invariant
        # coordinate summands can be proper canonical stages of the quotient.
        plane = ((2, -1), (-1, 2))
        _check(all(3*g[i][j] == plane[i][j] for i in range(2) for j in range(2)),
               "Unexpected plane metric")
        _check(all(g[i][j] == 0 for i in range(2) for j in range(2, 12)),
               "Plane is not orthogonal to the quotient lifts")
        weights = (1,)*9 + (Fraction(1, 3),)
        for i, j in product(range(10), repeat=2):
            expected_entry = 1 + (i == 0) + (j == 0) + (weights[i] if i == j else 0)
            _check(g[i+2][j+2] == expected_entry, "Unexpected quotient metric")
        # The invariant sublattices are D9 and the even multiples of h.
        q = determinant(tuple(row[2:] for row in g[2:]))
        _check(q == 4 * weights[-1], "Quotient determinant")
        _check(4**10 >= q**9 and (4 * weights[-1])**10 >= q, "Quotient slopes")
        # The line spanned by u+v detects instability but is not the first stage.
        _check((g[0][0]+2*g[0][1]+g[1][1])**12 < parent.det_squared, "Line test")

    stages = [RationalStage((), Fraction(1), None, 0)]
    units = tuple(tuple(int(i == j) for j in range(parent.rank)) for i in range(parent.rank))
    for rank in ((cut, parent.rank) if cut else (parent.rank,)):
        volume2 = determinant(tuple(row[:rank] for row in g[:rank]))
        previous = stages[-1]
        quotient = volume2 / previous.det_squared
        width = rank - previous.rank
        if previous.quotient_det_squared is not None:
            _check(previous.quotient_det_squared**width < quotient**previous.quotient_rank,
                   "Non-increasing quotient slopes")
        stages.append(RationalStage(units[:rank], volume2, quotient, width))
    return ParentProfile(parent, basis, tuple(stages))


def explain_gap() -> tuple[int, int, int]:
    """Split the two D12 sets into their shared and private parts."""
    two, three = lifted_rows(2), lifted_rows(3)
    shared = two & three
    old, new = two - shared, three - shared
    _check((len(shared), len(old), len(new)) == (540, 64, 64), "Set sizes")
    # Reflect the old private points in the ninth coordinate.
    mirror = {x[:8] + (-x[8],) + x[9:] for x in old}
    _check(len(mirror) == 64 and mirror <= shared, "Missing shared reflections")

    def degree(x, subset):
        return sum(_dot(x, y) == 2 for y in subset)

    outside = shared - mirror
    common = sum(_dot(x, y) == 2 for x, y in combinations(shared, 2))
    _check(common == 19096, "Shared contacts")
    for private, extra in ((old, 1), (new, 0)):
        _check(all(degree(x, private) == 27 for x in private), "Internal degree")
        _check(all(degree(x, outside) == 45 for x in private), "External degree")
        _check(all(degree(x, mirror) == extra for x in private), "Mirror degree")
        _check(all(degree(y, private) == extra for y in mirror), "Reverse degree")
    return common, len(old) * 27 // 2, len(old)


def main() -> None:
    for case in (1, 2, 3):
        graph = contact_graph(case)
        profile = canonical_profile(case)
        print(f"Construction {case}: {len(graph.edges)} contacts, "
              f"{graph.antipodes} antipodes, ranks {profile.ranks}")
        if case != 1:
            s = Fraction(4, 3)
            _check(graph == contact_graph(case, s), "Marked graph changed")
            changed = canonical_profile(case, s)
            print(f"  Same contacts at {s}, ranks {changed.ranks}, "
                  f"chain {filtration_equations(changed.stages).chain}")
    common, internal, gap = explain_gap()
    print(f"Shared edges {common}, internal edges {internal} each, matching gap {gap}")


if __name__ == "__main__":
    main()
