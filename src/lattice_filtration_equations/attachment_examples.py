"""CCXIX. Lifts and isometries of a canonical plane followed by a line."""
from fractions import Fraction as F

from .advanced_examples import matmul, transpose
from .planar_attachment import PlanarAttachment, planar_attachment
from .planar_voronoi import PlanarCell
from .transformations import (
    Lattice, LatticeMap, TransformationDiagram, change_basis, identity_matrix,
    map_sum, prefix_inclusion, prefix_quotient,
)


def _require_flag(case):
    if (type(case) is not PlanarAttachment or type(case.plane) is not PlanarCell
            or type(case.plane.chart) is not LatticeMap
            or not case.verify(case.plane.lattice, case.translation, case.spacing_squared)
            or not case.canonical):
        raise ValueError("Expected a verified canonical plane followed by a line")


def _block(u, t, height=1):
    return ((*u[0], t[0]), (*u[1], t[1]), (0, 0, height))


def lift_diagram(case, shift=(0, 0)):
    """Compare the chosen integral section with the first orthogonal multiple.

    C and B are copies of the quotient at the input and output ports.
    N is the subgroup of B on which the orthogonal lift is integral.
    """
    _require_flag(case)
    if type(shift) is not tuple or len(shift) != 2 or any(type(x) is not int for x in shift):
        raise ValueError("Expected two integer lift coefficients")
    full, t, h = case.lattice, case.translation, case.spacing_squared
    i = prefix_inclusion(full, 2, "A")
    q = prefix_quotient(full, 2, "B")
    product = Lattice("P", _block(i.source.gram, (0, 0), h))
    j = prefix_inclusion(product, 2, "A")
    p = prefix_quotient(product, 2, "B")
    # Reconstruct the full Gram by pulling the product back over Q.
    chart = _block(identity_matrix(2), t)
    if (matmul(transpose(chart), matmul(product.gram, chart)) != full.gram
            or q.lift != ((-t[0],), (-t[1],), (1,)) or q.map.target != p.map.target):
        raise ArithmeticError("Projection or attachment mismatch")

    line = Lattice("C", ((h,),))
    unit = LatticeMap(line, product, ((0,), (0,), (1,)))
    section = LatticeMap(line, full, ((shift[0],), (shift[1],), (1,)))
    join = LatticeMap(product, full, _block(identity_matrix(2), shift))
    n = case.order
    multiple = Lattice("N", ((n*n*h,),))
    scale = LatticeMap(multiple, q.map.target, ((n,),))
    vertical = LatticeMap(multiple, full, tuple((n*x,) for x, in q.lift))
    # n times the chosen section is the orthogonal lift plus a plane map.
    delta = tuple(t[k]+shift[k] for k in range(2))
    correction = LatticeMap(multiple, i.source, tuple((n*x,) for x in delta))
    chosen = LatticeMap(multiple, line, ((n,),)).then(section)
    if (not vertical.is_isometric_embedding or not scale.is_isometric_embedding
            or chosen != map_sum(vertical, correction.then(i))
            or join.is_isometric_isomorphism != (delta == (0, 0))):
        raise ArithmeticError("Integral and orthogonal sections disagree")

    d = TransformationDiagram((i, j, q.map, p.map, unit, section, join, scale, vertical))
    c, o = d.C, d.O
    expanded = o * (c("A", "C")*c("P")*c("L")*c("B") + c("A", "C")*c("L")
                    + c("P")*c("B") + c("N")*c("L") + c("N")*c("B")) * o
    compact = o * (c("A", "C")*c("P", "L") + c("P", "N")*c("L", "B")
                   + c("L")*c("B")) * o
    if (not d.verify_rewrite(expanded, compact)
            or d.path("C", "L", "B").matrix != ((1,),)
            or d.path("A", "L", "B").matrix != ((0, 0),)):
        raise ArithmeticError("Lift triangles failed")
    return d, compact


def _refinement(case, u, sign):
    """Transport closed patches, signed differences and facet incidences."""
    def push(x):
        return tuple(a*x[0] + b*x[1] for a, b in u)

    # A rectangle's redundant diagonal can change with the reduction.
    # Label only genuine planar facets, by layer and relevant vector.
    rows = case.plane.bisectors
    labels = [(layer, push(row.vector)) if row.active else None
              for layer in ((0, 1) if sign == 1 else (1, 0)) for row in rows]
    result = {}
    for patch in case.overlaps:
        # Reversing the quotient swaps the layers. Recenter at the old
        # upper site before comparing with the new bottom cell.
        v = patch.center
        offset = (0, 0) if sign == 1 else v
        center = tuple(sign*z for z in push(v))
        vertices = {}
        for k, (x, y) in enumerate(patch.vertices):
            p = push((x-offset[0], y-offset[1]))
            tight = frozenset(label for label, indices in zip(labels, patch.incidence)
                              if label is not None and k in indices)
            vertices[p] = sign*patch.difference((x, y)), tight
        result[center] = vertices, patch.area, patch.integral_squared
    # The reflected witness returns to the slab by adding a target
    # generator. Its horizontal shift is -U t modulo the target plane.
    shift = (0, 0) if sign == 1 else push(case.translation)
    maxima = set()
    for x, y, s in case.witnesses:
        a, b = push((x, y))
        maxima.add(((a-shift[0]) % 1, (b-shift[1]) % 1, s if sign == 1 else 1-s))
    return result, maxima


def extension_diagram(source, target, arrow, sign=1):
    """Extend a plane isometry and a quotient sign across the two attachments.

    Use role names A, L, B and A1, L1, B1 so even a change of integral
    lift on one fixed plane can be drawn as two rows of a directed graph.
    """
    _require_flag(source)
    _require_flag(target)
    if (type(arrow) is not LatticeMap or not arrow.is_isometric_isomorphism
            or (arrow.source, arrow.target) != (source.plane.lattice, target.plane.lattice)
            or type(sign) is not int or sign not in (-1, 1)
            or source.spacing_squared != target.spacing_squared):
        raise ValueError("Expected isometries of the specified grades")
    left, right = source.lattice, Lattice("L1", target.lattice.gram)
    i, j = prefix_inclusion(left, 2, "A"), prefix_inclusion(right, 2, "A1")
    q, r = prefix_quotient(left, 2, "B"), prefix_quotient(right, 2, "B1")
    u = LatticeMap(i.source, j.source, arrow.matrix)
    v = LatticeMap(q.map.target, r.map.target, ((sign,),))
    t = source.translation
    shift = tuple(a*t[0] + b*t[1] - sign*z
                  for (a, b), z in zip(u.matrix, target.translation))
    if any(x.denominator != 1 for x in shift):
        raise ValueError("Grade isometries do not match the attachment classes")
    f = LatticeMap(left, right, _block(u.matrix, shift, sign))
    d = TransformationDiagram((i, j, q.map, r.map, u, v, f))
    c = d.C
    lower = c("A")*c("L")*c("B")*c("B1")
    expanded = lower + c("A")*c("A1")*c("L1")*c("B1") + c("A")*c("L")*c("L1")*c("B1")
    compact = lower + c("A")*c("L", "A1")*c("L1")*c("B1")
    if (not d.verify_rewrite(expanded, compact) or not f.is_isometric_isomorphism
            or matmul(f.matrix, q.lift) != matmul(r.lift, v.matrix)):
        raise ArithmeticError("Filtered isometry square failed")
    if (_refinement(source, u.matrix, sign) != _refinement(target, identity_matrix(2), 1)
            or source.covering_squared != target.covering_squared
            or source.mean_squared_error != target.mean_squared_error):
        raise ArithmeticError("Isometry failed to transport the refinement")
    return d, compact


def main():
    plane = Lattice("A", ((2, -1), (-1, 2)))
    t = F(1, 3), F(2, 3)
    for x in ((0, 0), (F(1, 2), 0), t):
        case = planar_attachment(plane, x, 4)
        d, term = lift_diagram(case)
        print(x, "order", case.order, "covering²", case.covering_squared,
              "mean", case.mean_squared_error, "commutes", d.check_commutes(term),
              "product isometry", d.maps["P", "L"].is_isometric_isomorphism)
    swap = change_basis(plane, ((0, 1), (1, 0)), "X")
    other = planar_attachment(swap.source, t, 4)
    d, term = extension_diagram(other, case, swap, -1)
    print("transport", sorted((e.source, e.sink) for e in term.operations),
          d.maps["L", "L1"].is_isometric_isomorphism)


if __name__ == "__main__":
    main()
