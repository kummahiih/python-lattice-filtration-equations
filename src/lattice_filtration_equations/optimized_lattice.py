"""Small exact factored determinant and quotient controls."""
from fractions import Fraction
from ._rational import native_fraction
from .factored_lattice import (
    LocalOracle, WeightedGraph, conventional_entry, quotient_restriction,
)
from .factored_metric import ProjectedMetric, orthogonal_block_invariants, spd_determinant, _exact


def two_row_data(f):
    r = native_fraction(f.rho)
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
    def block(rows):
        return tuple(tuple(entry(i,j) for j in rows) for i in rows)
    if f.kind == "B":
        pieces = [(block((0,1,2,3)),1)]
        if f.n>2:
            pieces.append((block((4,5)),f.n-2))
    else:
        pieces = [(block((0,1)),f.n)]
    return orthogonal_block_invariants(pieces).gram_determinant


def quotient_in_stages(entry, eliminated, rows):
    """Keep local cached Gram queries for each projected coordinate metric."""
    eliminated, rows = tuple(eliminated), tuple(rows)
    if len(set(eliminated+rows)) != len(eliminated)+len(rows):
        raise ValueError("must name distinct eliminated and surviving rows")
    metric = ProjectedMetric(entry)
    pivots = []
    for row in eliminated:
        metric,pivot = metric.project_away(row)
        pivots.append(pivot)
    return metric.restrict(rows),tuple(pivots)


def joint_two(entry, e, f, rows):
    """Independent two-by-two inverse of the simultaneously eliminated block."""
    rows = tuple(rows)
    if len(set((e,f)+rows)) != 2+len(rows):
        raise ValueError("must have disjoint coordinate lists")
    a,b,d = map(_exact,(entry(e,e),entry(e,f),entry(f,f)))
    delta = a*d-b*b
    if a<=0 or delta<=0:
        raise ValueError("elimination block is not positive definite")
    w = {i: (_exact(entry(i,e)),_exact(entry(i,f))) for i in rows}
    return tuple(tuple(_exact(entry(i,j)) - (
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
                local_one=local1, local_one_det=spd_determinant(local1), full_one_det=delta/p,
                local_two=local2, local_two_det=spd_determinant(local2), full_two_det=delta/(p*p1),
                pivots=(p,p1))
