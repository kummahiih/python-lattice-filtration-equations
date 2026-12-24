"""CCXVIII. Planar cells on the two sides of a filtered lattice map."""
from itertools import product

from .advanced_examples import matmul, transpose
from .dual_examples import determinant, rational_filtration
from .euclidean_minima import _box, _points, distance_squared
from .planar_voronoi import planar_voronoi
from .shifted_sections import adapted_smith
from .transformations import (
    Lattice, LatticeMap, TransformationDiagram, change_basis, identity_matrix,
    prefix_inclusion, prefix_quotient,
)


def index_eight(k, metric=((2, 0), (0, 7))):
    """CCXVII comparison and full cell in the given generators, not ambient axes."""
    if type(k) is not int or k not in range(4):
        raise ValueError("Expected a residue 0 through 3")
    basis = ((4, k), (0, 2))
    case = adapted_smith(metric, identity_matrix(2), basis, 2, (0, 1, 2))
    gram = matmul(transpose(basis), matmul(case.comparison.metric, basis))
    return case, planar_voronoi(Lattice("M", gram))


def reduction_diagram(arrow):
    """Compare two independently reduced charts via a given planar isometry."""
    if (type(arrow) is not LatticeMap or not arrow.is_isometric_isomorphism
            or arrow.source.rank != 2):
        raise ValueError("Expected a planar isometric isomorphism")
    left, right = map(planar_voronoi, (arrow.source, arrow.target))
    f, g = left.chart, right.chart
    names = (f.source.name, f.target.name, g.source.name, g.target.name)
    if len(set(names)) != 4:
        raise ValueError("Give all four chart objects distinct labels")
    link = f.then(arrow).then(g.inverse())
    d = TransformationDiagram((f, g, arrow, link))
    a, b, c, e = names
    term = d.O * (d.C(a) * d.C(b, c) * d.C(e)) * d.O
    moved = left.transport(arrow)
    if (not d.check_commutes(term) or not d.prove_paths((a,b,e), (a,c,e)).verify(d)
            or not link.is_isometric_isomorphism or moved.vertices != right.vertices
            or set(moved.facets) != set(right.facets) or moved.second_moment != right.second_moment):
        raise ArithmeticError("Chart square did not transport the cell")
    return d, term


def product_diagram(gram, lift=0):
    """Diagram of the first generator, projected quotient and their product.

    The first generator can mark an inherited line or a canonical stage.
    An integral lift of the quotient unit need not be orthogonal.
    """
    full = Lattice("L", gram)
    if full.rank != 2 or type(lift) is not int:
        raise ValueError("Expected a plane and an integral lift coefficient")
    i = prefix_inclusion(full, 1, "A")
    quotient = prefix_quotient(full, 1, "B")
    a, h = i.source.gram[0][0], quotient.map.target.gram[0][0]
    split = Lattice("P", ((a, 0), (0, h)))
    j = prefix_inclusion(split, 1, "A")
    projection = prefix_quotient(split, 1, "B")
    f = LatticeMap(split, full, ((1, lift), (0, 1)))
    d = TransformationDiagram((i, j, quotient.map, projection.map, f))
    c, o = d.C, d.O
    term = o * (c("A")*c("P")*c("L")*c("B") + c("A")*c("L") + c("P")*c("B")) * o
    if (not d.check_commutes(term) or j.then(f) != i
            or f.then(quotient.map) != projection.map
            or f.is_isometric_isomorphism != (f.matrix[0][1] == quotient.lift[0][0])):
        raise ArithmeticError("Section or projected quotient mismatch")
    return d, term


def scaled_d4_contacts():
    """Compare the scaled star-Gram shell to all signed two-coordinate roots.

    Output is in ambient integer coordinates BEFORE the common √2 stretch.
    No higher-dimensional Voronoi computation is used here.
    """
    columns = ((1,1,0,0), (1,0,1,0), (1,0,-1,0), (0,1,0,1))
    gram = matmul(columns, transpose(columns))
    lattice = Lattice("D4", tuple(tuple(2*x for x in row) for row in gram))
    zero = (0,)*4
    box, _ = _box(lattice, zero, 4, 100_000)
    shell = {tuple(sum(a*b for a, b in zip(row, point)) for row in transpose(columns))
             for point in _points(box) if point != zero and distance_squared(lattice, point, zero) <= 4}
    roots = {v for v in product((-1, 0, 1), repeat=4) if v.count(0) == 2}
    if abs(determinant(columns)) != 2 or lattice.det_squared != 64 or shell != roots:
        raise ArithmeticError("Scaled contact shell mismatch")
    return tuple(sorted(shell))


def main():
    print("scaled D4 contacts:", len(scaled_d4_contacts()))
    for k in range(4):
        case, cell = index_eight(k)
        d, term = product_diagram(cell.lattice.gram)
        split = planar_voronoi(d.nodes["P"])
        ranks = tuple(s.rank for s in rational_filtration(cell.lattice.gram))
        print(k, case.defects(1), ranks, len(cell.facets),
              cell.covering_squared, cell.mean_squared_error,
              cell.normalized_second_moment.radicand, "product", split.covering_squared,
              split.mean_squared_error, "commutes", d.check_commutes(term))
    new = change_basis(cell.lattice, ((3, 1), (1, 0)), "N")
    d, term = reduction_diagram(new)
    print("reduction square:", sorted((e.source, e.sink) for e in term.operations),
          d.check_commutes(term))


if __name__ == "__main__":
    main()
