"""XL: finite typed quotient descent and exact examples for Theorem 10.7(c,d)."""

from dataclasses import dataclass
from fractions import Fraction as F

from .slope_threshold_projection import orthogonal_cut
from .transformations import Lattice, LatticeMap, TransformationDiagram, prefix_inclusion, prefix_quotient


def _frozen_triangle(diagram, x, y, z):
    C, I, O = diagram.C, diagram.I, diagram.O
    compact = O * ((C(x) * (C(y) + I)) * C(z)) * O
    explicit = O * ((C(x) * C(y, z)) + (C(y) * C(z))) * O
    if not diagram.verify_rewrite(compact, explicit):
        raise ArithmeticError("Typed diagram does not commute")
    return compact


def descend(q, h, section):
    """Infer a missing quotient arrow using an integral right inverse.

    The section is algebraic, not necessarily the orthogonal lift.
    Reject if the suggested arrow does not reproduce h on all of M.
    Two checked triangles keep a section and quotient from creating a
    cycle in the graph used to verify parallel paths.
    """
    if q.source != h.source or section.then(q) != LatticeMap.identity(q.target):
        raise ValueError("Expected a common source and a right inverse of the quotient")
    if len({q.source.name, q.target.name, h.target.name}) != 3:
        raise ValueError("Expected three distinct typed labels")
    # The optional factor retains the two known edges and proposes a new
    # one. The graph supplies endpoints, not its matrix.
    x, y, z = q.target.name, q.source.name, h.target.name
    skeleton = TransformationDiagram((section, h))
    C, I, O = skeleton.C, skeleton.I, skeleton.O
    known = O * ((C(x) * C(y)) + (C(y) * C(z))) * O
    candidate = O * ((C(x) * (C(y) + I)) * C(z)) * O
    proposed = tuple(sorted((e.source, e.sink) for e in (candidate - known).operations))
    if proposed != ((x, z),):
        raise ArithmeticError("Graph failed to infer one shortcut")
    g = skeleton.path(x, y, z)
    if q.then(g) != h:
        raise ValueError("Map does not descend: it does not kill the quotient kernel")
    _frozen_triangle(TransformationDiagram((section, h, g)), x, y, z)
    _frozen_triangle(TransformationDiagram((q, g, h)), y, x, z)
    return g


@dataclass(frozen=True)
class ShiftExample:
    norm_sq: F
    shifted_cut: tuple
    unshifted_cut: tuple
    shifted_zero: bool
    unshifted_zero: bool


def shifted_example():
    src = Lattice("M", ((1, 0), (0, 4)))
    dst = Lattice("N", ((4, 0), (0, 16)))
    f = LatticeMap(src, dst, ((1, 0), (0, 1)))
    i = prefix_inclusion(src, 1, "F")
    q = prefix_quotient(dst, 1, "N/G").map
    restricted = i.then(f)
    h = restricted.then(q)
    # The full pullback is exactly 4*G_M, so log ||f|| = log 2.
    if f.pullback() != tuple(tuple(4*x for x in row) for row in src.gram):
        raise ArithmeticError("The exact norm is not the expected scale")
    _frozen_triangle(TransformationDiagram((restricted, q, h)), "F", "N", "N/G")
    actual_cut = orthogonal_cut((2, 4), -2).largest
    wrong_cut = orthogonal_cut((2, 4), 0).largest
    return ShiftExample(F(4), actual_cut, wrong_cut, not any(h.matrix[0]),
                        not any(x for row in restricted.matrix for x in row))


def chain_example():
    """The two chain inequalities are both strict in this skew example."""
    M = Lattice("M", ((5, 1), (1, 1)))
    A = prefix_inclusion(M, 1, "A")
    Q = prefix_quotient(M, 1, "Q")
    q = Q.map
    T = Lattice("T", q.target.gram)
    h = LatticeMap(M, T, ((0, 1),))
    section = LatticeMap(q.target, M, ((0,), (1,)))
    second_section = LatticeMap(q.target, M, ((1,), (1,)))
    g = descend(q, h, section)
    if (descend(q, h, second_section) != g or
            not g.is_isometric_isomorphism or not Q.verify()):
        raise ArithmeticError("Descent depends on the chosen section")
    return A.source.det_squared, q.target.det_squared, g.matrix


def main():
    print("Shifted versus unshifted:", shifted_example())
    a, q, g = chain_example()
    print(f"Chain: piece volumes² {a}, {q}; induced map {g}")


if __name__ == "__main__":
    main()
