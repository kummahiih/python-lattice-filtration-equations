"""More worked examples: filtration interleavings and exact quotient maps."""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_rational, native_fraction
from functools import reduce
from itertools import combinations
from operator import add, mul

from category_equations import from_operator
from .examples import CoordinateLattice, WorkedExample, compare_modes, orthogonal_filtration
from .semantics import context_equal
from .saturation import saturate
from .egraph import expression_cost


def summand_grid():
    """All six interleavings of two rank-two coordinate filtrations.

    Ambient squared lengths (1,9,4,9), with summands on axes 1,2 and 3,4.
    A grid vertex M_ij is the sum of the first i and first j axes of
    the respective summands. This graph is not itself a canonical chain.
    """
    lengths = (1, 9, 4, 9)
    nodes = {f"M{i}{j}": CoordinateLattice(lengths, frozenset(
        tuple(range(1, i+1)) + tuple(range(3, 3+j))))
        for i in range(3) for j in range(3)}
    I, O, C = from_operator(lambda a,b: None)
    paths = []
    for steps in combinations(range(4), 2):
        i = j = 0
        path = ["M00"]
        for k in range(4):
            if k in steps:
                i += 1
            else:
                j += 1
            path.append(f"M{i}{j}")
        paths.append(tuple(path))
    expanded = reduce(add, (reduce(mul, (C(v) for v in path)) for path in paths))
    # Three rectangles in the middle, with common entry and exit.
    compact = C("M00") * (
        C("M10")*C("M20")*C("M21")
        + C("M10","M01")*C("M11")*C("M21","M12")
        + C("M01")*C("M02")*C("M12")
    ) * C("M22")
    return WorkedExample("two summand filtrations", nodes, I, O, C, expanded, compact), tuple(paths)


def merged_summand_filtration():
    """Recover the canonical path by merging the slopes of both summands."""
    e, _ = summand_grid()
    stages, lattices, quotients = orthogonal_filtration((1,9,4,9))
    by_axes = {v.axes: name for name,v in e.nodes.items()}
    names = tuple(by_axes[v.axes] for v in lattices)
    chain = reduce(mul, (e.C(name) for name in names))
    return e, names, chain, stages, quotients


def tied_refinement():
    """The last equal-slope block in the summand grid has two refinements."""
    e, names, _, _, _ = merged_summand_filtration()
    C, I = e.C, e.I
    expanded = (C("M11")*C("M21")*C("M22")
                + C("M11")*C("M12")*C("M22")
                + C("M11")*C("M22"))
    compact = C("M11")*(C("M21","M12")+I)*C("M22")
    return WorkedExample("equal slopes across summands", e.nodes, I, e.O, C,
                         expanded, compact)


def meet_join_diamond():
    """Coordinate intersection and sum, not overloaded graph + or -."""
    lengths = (1,4,9,16)
    a = CoordinateLattice(lengths, frozenset({1,2}))
    b = CoordinateLattice(lengths, frozenset({2,3}))
    meet = CoordinateLattice(lengths, a.axes & b.axes)
    join = CoordinateLattice(lengths, a.axes | b.axes)
    I,O,C = from_operator(lambda a,b: None)
    expanded = C("M")*C("A")*C("J") + C("M")*C("B")*C("J")
    compact = C("M")*C("A","B")*C("J")
    return WorkedExample("coordinate meet and join",
                         {"M":meet,"A":a,"B":b,"J":join},
                         I,O,C,expanded,compact)


def transpose(a):
    a=tuple(tuple(row) for row in a)
    if a and any(len(row)!=len(a[0]) for row in a):
        raise ValueError("Expected rectangular matrix")
    return tuple(zip(*a))


def matmul(a,b):
    a,b=tuple(tuple(map(native_rational,row)) for row in a),tuple(tuple(map(native_rational,row)) for row in b)
    if (not a or not b or len(a[0]) != len(b)
            or any(len(row)!=len(a[0]) for row in a)
            or any(len(row)!=len(b[0]) for row in b)):
        raise ValueError("Incompatible matrix shapes")
    return tuple(tuple(sum((x*y for x,y in zip(row,col)), F(0))
                       for col in transpose(b)) for row in a)


def _identity(n):
    return tuple(tuple(F(i == j) for j in range(n)) for i in range(n))


def projection(gram, k):
    """G-orthogonal projection away from the first k coordinate axes.

    Matrices act on coefficient columns. The basis vectors need not be
    orthogonal. Gaussian elimination solves G[:k,:k] X = G[:k,:].
    The function assumes a positive definite Gram; this example only uses
    the explicitly verified positive definite matrix in quotient_tower.
    """
    n = len(gram)
    if type(k) is not int or not 0 <= k <= n:
        raise ValueError("Invalid kernel rank")
    if k == 0:
        return _identity(n)
    aug = [[native_fraction(x) for x in gram[i][:k]] + [native_fraction(x) for x in gram[i]]
           for i in range(k)]
    for i in range(k):
        pivot = aug[i][i]
        if pivot <= 0:
            raise ValueError("Expected positive definite leading block")
        aug[i] = [x/pivot for x in aug[i]]
        for j in range(k):
            if j != i:
                factor = aug[j][i]
                aug[j] = [x-factor*y for x,y in zip(aug[j],aug[i])]
    return tuple(tuple(F(i == j) - (aug[i][k+j] if i < k else 0)
                       for j in range(n)) for i in range(n))


def projected_gram(gram, k):
    """Gram of the projected remaining coordinate basis, not a submatrix."""
    p = projection(gram,k)
    columns = tuple(row[k:] for row in p)
    if k == len(gram):
        return ()
    return matmul(transpose(columns), matmul(gram,columns))


@dataclass
class QuotientTower:
    gram: tuple
    projections: dict
    I: object
    O: object
    C: object
    expanded: object
    compact: object

    def edge_map(self, a, b):
        """Map Q_a -> Q_b, represented in ambient coordinates on im(P_a).

        Q_0=L, Q_1=L/<e1>, Q_2=L/<e1,e2>. A map is induced by
        projecting the representative in the orthogonal complement.
        """
        if a not in self.projections or b not in self.projections or a >= b:
            raise ValueError("Not a forward quotient map")
        return self.projections[b]

    def check_maps(self, term):
        try:
            for edge in term.operations:
                a,b = edge.source,edge.sink
                p = self.edge_map(a,b)
                if matmul(p,self.projections[a]) != p:
                    return False
                if matmul(self.projections[b],p) != p:
                    return False
        except (ValueError, KeyError):
            return False
        return True

    def verify(self):
        return (context_equal(self.expanded,self.compact)
                and self.check_maps(self.expanded)
                and self.check_maps(self.compact)
                and matmul(self.edge_map(1,2),self.edge_map(0,1))
                    == self.edge_map(0,2))


def quotient_tower():
    """A rank-three nonorthogonal lattice with a chosen saturated flag.

    The leading principal determinants are 4,35,539, so G is positive
    definite. This flag is chosen, not claimed to be canonical.
    Each quotient is a projected lattice; P_k(L) lives in the same ambient
    rational vector space but need not be a sublattice of L.
    """
    g = ((4,1,1),(1,9,2),(1,2,16))
    ps = {k:projection(g,k) for k in range(3)}
    I,O,C = from_operator(lambda a,b: None)
    expanded = C(0)*C(1)*C(2) + C(0)*C(2)
    compact = C(0)*(C(1)+I)*C(2)
    return QuotientTower(g,ps,I,O,C,expanded,compact)


def main():
    e, paths = summand_grid()
    _, names, chain, _, quotients = merged_summand_filtration()
    print("All", len(paths), "interleavings:", e.compact)
    print("Canonical merge:", chain)
    print("Quotient rank and squared covolume:",
          [(q.rank,q.det_squared) for q in quotients])
    for example in (e,tied_refinement(),meet_join_diamond()):
        assert example.verify()
        print("\n" + example.name)
        print("human form:", example.compact, "cost", expression_cost(example.compact))
        for mode,r,seconds in compare_modes(example,max_rounds=3,max_nodes=1000):
            print(mode, r.original_cost, "->", r.cost, "nodes", r.created_enodes,
                  "proposals", r.proposals, r.stop_reason, f"{seconds:.6f}s")
            print(" ",r.expression)
    q = quotient_tower()
    assert q.verify()
    print("\nProjected quotient tower:", q.compact)
    print("P1:",q.projections[1])
    print("P2:",q.projections[2])
    for mode in ("plain","intersection","lattice"):
        r = saturate(q.expanded,mode=mode,max_rounds=3,max_nodes=1000)
        assert r.verify() and q.check_maps(r.expression)
        print(mode,r.original_cost,"->",r.cost,r.expression)


if __name__ == "__main__":
    main()
