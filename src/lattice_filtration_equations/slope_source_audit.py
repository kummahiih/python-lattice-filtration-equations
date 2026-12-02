"""Exact Euclidean rank-two checks for the proof of Lemma 10.10."""
from math import gcd

from .semantics import context_equal
from .transformations import Lattice, LatticeMap, TransformationDiagram


def _vector(v):
    v = tuple(v)
    if len(v) != 2 or any(type(x) is not int for x in v):
        raise ValueError("Expected two integer coordinates")
    return v


def _pair(gram, u, v):
    return sum(u[i] * gram[i][j] * v[j] for i in range(2) for j in range(2))


def line_saturation(gram, vector):
    """Return index, squared primitive norm, squared original norm."""
    ambient = Lattice("Y", gram)
    if ambient.rank != 2:
        raise ValueError("Expected rank two")
    u = _vector(vector)
    g = gcd(*u)
    if not g:
        raise ValueError("Expected a nonzero vector")
    p = tuple(x // g for x in u)
    return g, _pair(ambient.gram, p, p), _pair(ambient.gram, u, u)


def _diamond(maps):
    diagram = TransformationDiagram(maps)
    C, I, O = diagram.C, diagram.I, diagram.O
    # Fixed evaluation order; no general associativity assertion.
    optional = ((C("W") * (C("P", "Y") + I)) * C("Q"))
    direct = O * (C("W") * C("Q")) * O
    reduced = (O * optional * O) - direct
    expanded = O * ((C("W") * C("P", "Y")) + (C("P", "Y") * C("Q"))) * O
    return context_equal(reduced, expanded), diagram.check_commutes(reduced)


def parallelogram(gram, u, v):
    """Check independent primitive lines W=Zu and V=Zv in Y=Z².

    Return (index, squared projected norm, squared contraction factor,
    squared overall covolume ratio, frozen graph check, typed diamond check).
    """
    Y = Lattice("Y", gram)
    if Y.rank != 2:
        raise ValueError("Expected rank two")
    u, v = _vector(u), _vector(v)
    if gcd(*u) != 1 or gcd(*v) != 1:
        raise ValueError("Expected primitive generators")
    a, b, c = (_pair(Y.gram, u, u), _pair(Y.gram, u, v), _pair(Y.gram, v, v))
    delta = u[0] * v[1] - u[1] * v[0]
    if not delta:
        raise ValueError("Expected distinct lines")
    W, P = (Lattice(label, ((a,),)) for label in ("W", "P"))
    Q = Lattice("Q", ((Y.det_squared / c,),))
    quotient = LatticeMap(Y, Q, ((v[1], -v[0]),))
    induced = LatticeMap(P, Q, ((delta,),))
    sides = (LatticeMap(W, P, ((1,),)), LatticeMap(W, Y, ((u[0],), (u[1],))), quotient)
    projection = induced.pullback()[0][0]
    contraction = projection / a
    ratio = a * c / Y.det_squared
    index = abs(delta)
    if projection != a - b*b/c or not 0 < contraction <= 1 or ratio * contraction != index**2:
        raise ArithmeticError("Projection/index identity failed")
    graph, paths = _diamond((*sides, induced))
    bad_graph, bad_paths = _diamond((*sides, LatticeMap(P, Q, ((delta+1,),))))
    if not (graph and paths and bad_graph and not bad_paths):
        raise ArithmeticError("Graph/typed separation failed")
    return index, projection, contraction, ratio, graph, paths


def expansiveness_control():
    """A commuting diamond with index one, but an expansive induced map."""
    W, P, Y = (Lattice(label, ((1,),)) for label in ("W", "P", "Y"))
    Q = Lattice("Q", ((4,),))
    edge = LatticeMap(P, Q, ((1,),))
    graph, paths = _diamond((LatticeMap(W, P, ((1,),)), LatticeMap(W, Y, ((1,),)),
                             LatticeMap(Y, Q, ((1,),)), edge))
    return graph, paths, edge.pullback()[0][0] / P.det_squared, P.det_squared / Q.det_squared


def main():
    gram = ((1, 0), (0, 1))
    print("index, projected norm², contraction², covolume ratio², graph, maps:",
          parallelogram(gram, (1, 0), (1, 2)))
    print("rank-one saturation:", line_saturation(gram, (2, 4)))
    print("expansive control:", expansiveness_control())


if __name__ == "__main__":
    main()
