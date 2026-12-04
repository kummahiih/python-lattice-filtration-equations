"""Small exact factored determinant and quotient controls for Corpus E."""
from fractions import Fraction
from functools import lru_cache

from .factored_lattice import (
    LocalOracle, WeightedGraph, conventional_entry, quotient_restriction,
)


def determinant(a):
    """Exact elimination for a symmetric positive definite principal block."""
    a = [list(map(Fraction, row)) for row in a]
    if any(len(row) != len(a) for row in a):
        raise ValueError("matrix must be square")
    result = Fraction(1)
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            raise ValueError("expected positive successive pivots")
        result *= pivot
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                a[i][j] -= a[i][k] * a[k][j] / pivot
    return result


def two_row_data(f):
    r = Fraction(f.rho)
    h, k, c = r + 1, r + 2, Fraction(1 + f.t)
    return h, k, c


def determinant_conventional(f):
    """Direct symbolic block determinant and one short rank-one update."""
    h, k, c = two_row_data(f)
    if f.kind == "S":
        return (k*k-c*c) ** f.n
    d = h*h-1
    if f.kind == "B":
        return d**(f.n-1) * (d+2*h)
    return d**f.n


def determinant_graph(f):
    """Read only graph blocks with distinct certificates and multiply."""
    entry = WeightedGraph.from_family(f).entry
    def det_on(rows):
        return determinant(tuple(tuple(entry(i,j) for j in rows) for i in rows))
    if f.kind == "B":
        touched = det_on((0, 1, 2, 3))
        return touched * (det_on((4, 5)) ** (f.n-2) if f.n>2 else 1)
    return det_on((0, 1)) ** f.n


def quotient_in_stages(entry, eliminated, rows):
    """Keep local cached Gram queries for each projected coordinate metric."""
    eliminated, rows = tuple(eliminated), tuple(rows)
    if len(set(eliminated+rows)) != len(eliminated)+len(rows):
        raise ValueError("must name distinct eliminated and surviving rows")
    get = lru_cache(maxsize=None)(entry)
    pivots = []
    for e in eliminated:
        pivot = Fraction(get(e,e))
        if pivot <= 0:
            raise ValueError("eliminated coordinates must have positive norm")
        pivots.append(pivot)
        def after(i,j, previous=get, eliminated_row=e, d=pivot):
            return previous(i,j)-Fraction(previous(i,eliminated_row))*previous(eliminated_row,j)/d
        get = lru_cache(maxsize=None)(after)
    return (tuple(tuple(Fraction(get(i,j)) for j in rows) for i in rows), tuple(pivots))


def joint_two(entry, e, f, rows):
    """Independent two-by-two inverse of the simultaneously eliminated block."""
    rows = tuple(rows)
    if len(set((e,f)+rows)) != 2+len(rows):
        raise ValueError("must have disjoint coordinate lists")
    a,b,d = map(Fraction,(entry(e,e),entry(e,f),entry(f,f)))
    delta = a*d-b*b
    if a<=0 or delta<=0:
        raise ValueError("elimination block is not positive definite")
    w = {i: (Fraction(entry(i,e)),Fraction(entry(i,f))) for i in rows}
    return tuple(tuple(Fraction(entry(i,j)) - (
        d*w[i][0]*w[j][0]-b*(w[i][0]*w[j][1]+w[i][1]*w[j][0])+a*w[i][1]*w[j][1])/delta
        for j in rows) for i in rows)


def elimination_summary(f, graph=False):
    """Exact Gram determinants, squared covolume and local metric results."""
    entry = WeightedGraph.from_family(f).entry if graph else lambda i,j:conventional_entry(f,i,j)
    g = LocalOracle(entry)
    delta = determinant_graph(f) if graph else determinant_conventional(f)
    (local1, (p,)) = quotient_in_stages(g, (1,), (0,2))
    (local2, (p0,p1)) = quotient_in_stages(g, (1,2), (0,3))
    if p0 != p or local1 != quotient_restriction(g,1,(0,2)) or local2 != joint_two(g,1,2,(0,3)):
        raise ArithmeticError("local certificates disagree")
    return dict(rank=2*f.n, determinant=delta, covolume_squared=delta,
                dual_determinant=1/delta, quotient_rank=2*f.n-1,
                local_one=local1, local_one_det=determinant(local1), full_one_det=delta/p,
                local_two=local2, local_two_det=determinant(local2), full_two_det=delta/(p*p1),
                pivots=(p,p1))
