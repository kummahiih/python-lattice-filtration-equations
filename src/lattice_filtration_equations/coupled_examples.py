"""Worked higher-rank flags with exact low-rank quotient certificates.

The main solver still does not discover arbitrary higher-rank canonical
flags. Here a human supplies an integral adapted basis and stage ranks;
the verifier checks saturation, projected quotient semistability, and
strict slope order using the existing exact rank-one/two arithmetic.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import reduce
from itertools import permutations
from operator import add, mul

from category_equations import from_operator
from ._rational import native_fraction
from .advanced_examples import matmul, projected_gram
from .dual_examples import (
    _rational_matrix, determinant, inverse, rational_filtration, restricted_gram,
)
from .egraph import expression_cost
from .semantics import context_equal
from .saturation import saturate


def units(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def block_gram(k, h=((2,1),(1,2))):
    """Kronecker Gram K tensor H, ordered by blocks."""
    return tuple(tuple(a*b for a in row for b in hr)
                 for row in k for hr in h)


@dataclass(frozen=True)
class QuotientCertificate:
    rank: int
    gram: tuple
    det_squared: F
    semistable: bool

    def __post_init__(self):
        # Supplied records can compare equal to reconstructed ones while
        # retaining bounded powers or using float division for reciprocals.
        # Leave invalid types intact so verification still rejects them.
        if type(self.det_squared) in (int, F):
            object.__setattr__(self, "det_squared", native_fraction(self.det_squared))

    def compare_slope(self, other):
        a = self.det_squared ** other.rank
        b = other.det_squared ** self.rank
        return (a > b) - (a < b)


@dataclass(frozen=True)
class FlagCertificate:
    gram: tuple
    basis: tuple
    ranks: tuple
    quotients: tuple
    cumulative_det_squared: tuple

    def verify(self):
        """Reconstruct every quotient, determinant and semistability witness.

        The ordinary model covers rank-one/two quotients. The A2 model
        also covers rank-four quotients in a certified tensor chart.
        """
        try:
            def exact_rows(rows, integral=False):
                return (type(rows) is tuple and all(type(row) is tuple
                        and all(type(x) is int if integral else type(x) in (int,F)
                                for x in row) for row in rows))
            if (not exact_rows(self.gram) or not exact_rows(self.basis,True)
                    or type(self.ranks) is not tuple or len(self.ranks)<2
                    or any(type(r) is not int for r in self.ranks)
                    or type(self.quotients) is not tuple
                    or len(self.quotients)!=len(self.ranks)-1
                    or type(self.cumulative_det_squared) is not tuple
                    or len(self.cumulative_det_squared)!=len(self.ranks)
                    or any(type(d) not in (int,F) for d in self.cumulative_det_squared)):
                return False
            for q in self.quotients:
                if (type(q) is not QuotientCertificate or type(q.rank) is not int
                        or not exact_rows(q.gram) or type(q.det_squared) not in (int,F)
                        or type(q.semistable) is not bool):
                    return False
            widths=tuple(b-a for a,b in zip(self.ranks,self.ranks[1:]))
            if all(w in (1,2) for w in widths):
                expected=certify_flag(self.gram,self.basis,self.ranks)
            elif all(w in (2,4) for w in widths):
                # Recover the supplied component Gram and component basis
                # only if the actual full data have the advertised tensor form.
                n=len(self.gram)
                if n%2 or any(r%2 for r in self.ranks):
                    return False
                k=tuple(tuple(F(self.gram[i][j])/2 for j in range(0,n,2))
                        for i in range(0,n,2))
                b=tuple(tuple(self.basis[i][j] for j in range(0,n,2))
                        for i in range(0,n,2))
                if self.gram!=block_gram(k) or self.basis!=block_gram(b,((1,0),(0,1))):
                    return False
                from .a2_blocks import certify_a2_flag
                expected=certify_a2_flag(k,b,tuple(r//2 for r in self.ranks))
            else:
                return False
            return self==expected
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError,NotImplementedError):
            return False

    @property
    def increasing(self):
        return (bool(self.quotients) and len(self.quotients)==len(self.ranks)-1
                and all(a.compare_slope(b) < 0
                        for a,b in zip(self.quotients,self.quotients[1:])))

    @property
    def canonical(self):
        return self.verify() and self.increasing and all(q.semistable for q in self.quotients)


def certify_flag(matrix, basis, ranks):
    """Check a supplied full flag with rank-one/two quotient blocks.

    Rows of basis are integral coefficient vectors. A unimodular full
    basis makes every prefix saturated. Sylvester's criterion checks
    positive definiteness exactly. For each stage, use the Schur
    complement after projection away from the previous prefix, then
    restrict to the next quotient's generators. The characterization
    by semistable quotients and strictly increasing slopes identifies
    a canonical filtration. No search for the adapted basis is done.
    """
    g = _rational_matrix(matrix)
    n = len(g)
    basis = tuple(tuple(row) for row in basis)
    ranks = tuple(ranks)
    if any(g[i][j] != g[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Gram must be symmetric")
    if any(determinant(tuple(row[:i] for row in g[:i])) <= 0
           for i in range(1,n+1)):
        raise ValueError("Gram must be positive definite")
    if (len(basis) != n or any(len(row) != n for row in basis)
            or any(type(x) is not int for row in basis for x in row)
            or abs(determinant(basis)) != 1):
        raise ValueError("Expected a unimodular integral adapted basis")
    if (len(ranks) < 2 or ranks[0] != 0 or ranks[-1] != n
            or any(type(r) is not int for r in ranks)
            or any(b-a not in (1,2) for a,b in zip(ranks,ranks[1:]))):
        raise ValueError("Expected a complete flag with rank-one/two quotients")
    adapted = restricted_gram(g,basis)
    covolumes = tuple(determinant(restricted_gram(g,basis[:r])) for r in ranks)
    quotients = []
    for i,(a,b) in enumerate(zip(ranks,ranks[1:])):
        p = projected_gram(adapted,a)
        width = b-a
        q = tuple(row[:width] for row in p[:width])
        d = determinant(q)
        if d != covolumes[i+1]/covolumes[i]:
            raise AssertionError("Projected and cumulative determinants disagree")
        semistable = len(rational_filtration(q)) == 2
        quotients.append(QuotientCertificate(width,q,d,semistable))
    return FlagCertificate(g,basis,ranks,tuple(quotients),covolumes)


def coupled_rank_four():
    """Two equal semistable A2 blocks with a strong nonorthogonal coupling.

    K=[[4,3],[3,4]], H=[[2,1],[1,2]]. The mixed stage is the difference
    between matching basis vectors in the two components.
    """
    g = block_gram(((4,3),(3,4)))
    coordinate = certify_flag(g,units(4),(0,2,4))
    mixed_basis = ((1,0,-1,0),(0,1,0,-1),(0,0,1,0),(0,0,0,1))
    mixed = certify_flag(g,mixed_basis,(0,2,4))
    return coordinate,mixed


def uncoupled_rank_four():
    """Same individual blocks, no coupling; the equal-slope blocks merge."""
    g = block_gram(((4,0),(0,4)))
    return certify_flag(g,units(4),(0,2,4))


def coupled_rank_six():
    """Three mutually coupled rank-two blocks; certify the projected flag."""
    g = block_gram(((2,1,1),(1,5,2),(1,2,10)))
    return certify_flag(g,units(6),(0,2,4,6))


def _dual_basis(basis):
    # The inverse transpose of a unimodular integral matrix is integral.
    inv = inverse(basis)
    return tuple(tuple(int(inv[j][i]) for j in range(len(basis)))
                 for i in range(len(basis)))


def reverse_dual_flag(flag):
    """Verify the annihilator flag in the dual metric, not discover it."""
    if type(flag) is not FlagCertificate or not flag.verify():
        raise ValueError("Invalid input flag certificate")
    n = len(flag.basis)
    b = tuple(reversed(_dual_basis(flag.basis)))
    ranks = tuple(n-r for r in reversed(flag.ranks))
    dual = certify_flag(inverse(flag.gram),b,ranks)
    if [(q.rank,q.det_squared) for q in dual.quotients] != [
            (q.rank,1/q.det_squared) for q in reversed(flag.quotients)]:
        raise AssertionError("Dual quotient determinants failed to reciprocate")
    return dual


@dataclass
class CoupledDiagram:
    coordinate: FlagCertificate
    mixed: FlagCertificate
    I: object
    O: object
    C: object
    expanded: object
    compact: object
    selected: object
    canonical_chain: object

    def verify(self):
        expected = {("Z",s) for s in ("U","V","W")} | {
            (s,"L") for s in ("U","V","W")} | {("Z","L")}
        edges = lambda t: {(e.source,e.sink) for e in t.operations}
        return (self.mixed.canonical and not self.coordinate.canonical
                and edges(self.expanded) == expected
                and self.compact.sinks == {"Z"} and self.compact.sources == {"L"}
                and context_equal(self.expanded,self.compact)
                and context_equal(self.selected,self.canonical_chain)
                and edges(self.canonical_chain) == {("Z","W"),("W","L")})


def coupled_diagram():
    """Symbolic selection from three actual saturated rank-two candidates.

    Z and L are the zero and full lattices. U,V are coordinate component
    sublattices; W is the mixed difference sublattice. Each is a prefix
    of a unimodular basis. The geometric certificate selects W.
    """
    coordinate,mixed = coupled_rank_four()
    I,O,C = from_operator(lambda a,b: None)
    expanded = reduce(add, [C("Z")*C(s)*C("L") for s in ("U","V","W")]
                      + [C("Z")*C("L")])
    compact = C("Z")*(C("U","V","W")+I)*C("L")
    excluded = C("Z")*(C("U","V")+I)*C("L")
    # Removing a graph term removes exposed ports as well; restore them.
    selected = compact - excluded + C("Z")*O + O*C("L")
    canonical = C("Z")*C("W")*C("L")
    return CoupledDiagram(coordinate,mixed,I,O,C,expanded,compact,selected,canonical)


def six_block_orders():
    """Compare all orders of three rank-two coordinate components."""
    g = coupled_rank_six().gram
    u = units(6)
    return tuple((order,certify_flag(g,tuple(u[2*i+j] for i in order for j in (0,1)),
                                    (0,2,4,6)))
                 for order in permutations(range(3)))


def main():
    coordinate,mixed = coupled_rank_four()
    for name,flag in (("uncoupled",uncoupled_rank_four()),
                      ("coordinate",coordinate),("mixed",mixed),
                      ("rank six",coupled_rank_six()),
                      ("dual rank six",reverse_dual_flag(coupled_rank_six()))):
        print(name, "quotient squared covolumes",
              [str(q.det_squared) for q in flag.quotients],
              "semistable", [q.semistable for q in flag.quotients],
              "strictly increasing",flag.increasing)
    print("rank-six component orders:")
    for order,flag in six_block_orders():
        print(order, [str(q.det_squared) for q in flag.quotients],flag.canonical)
    d = coupled_diagram()
    assert d.verify()
    print("Candidate diagram:",d.compact)
    print("Canonical selection:",d.canonical_chain)
    for name,term,human in (("candidate family",d.expanded,d.compact),
                            ("selected flag",d.selected,d.canonical_chain)):
        print(name,"human cost",expression_cost(human))
        for mode in ("plain","intersection","lattice"):
            r=saturate(term,mode=mode,max_rounds=3,max_nodes=1000)
            assert r.verify() and context_equal(r.expression,human)
            print(mode,r.original_cost,"->",r.cost,"nodes",r.created_enodes,
                  "proposals",r.proposals,r.stop_reason,r.expression)


if __name__ == "__main__":
    main()
