"""Exact dual-filtration and nonorthogonal decomposition examples.

The arithmetic delegates canonical stage discovery to the existing solver
after clearing rational denominators. The graph algebra represents the
inclusion relationships; annihilator duality is an external interpretation,
not an assumed new identity of the upstream operators.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction, native_rational
from functools import reduce
from math import lcm
from operator import mul

from category_equations import from_operator
from .filtration import canonical_filtration
from .advanced_examples import matmul, transpose, projected_gram
from .examples import equal_slope_diamond
from .egraph import expression_cost
from .semantics import context_equal
from .saturation import saturate


def _rational_matrix(matrix):
    rows = tuple(tuple(row) for row in matrix)
    if not rows or any(len(row) != len(rows) for row in rows):
        raise ValueError("Expected a nonempty square matrix")
    if any(type(x) not in (int, F) for row in rows for x in row):
        raise ValueError("Use exact integers or Fractions")
    return tuple(tuple(native_fraction(x) for x in row) for row in rows)


def inverse(matrix):
    """Exact inverse by Gaussian elimination with row pivoting."""
    a = _rational_matrix(matrix)
    n = len(a)
    rows = [list(row) + [F(i == j) for j in range(n)]
            for i, row in enumerate(a)]
    for i in range(n):
        pivot = next((j for j in range(i,n) if rows[j][i]), None)
        if pivot is None:
            raise ValueError("Singular matrix")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        p = rows[i][i]
        rows[i] = [x/p for x in rows[i]]
        for j in range(n):
            if j != i:
                factor = rows[j][i]
                rows[j] = [x-factor*y for x,y in zip(rows[j],rows[i])]
    return tuple(tuple(row[n:]) for row in rows)


def determinant(matrix):
    """Exact determinant, with rank-zero determinant one."""
    if not matrix:
        return F(1)
    rows = [list(row) for row in _rational_matrix(matrix)]
    n = len(rows)
    d = F(1)
    for i in range(n):
        j = next((j for j in range(i,n) if rows[j][i]), None)
        if j is None:
            return F(0)
        if j != i:
            rows[i], rows[j] = rows[j], rows[i]
            d = -d
        p = rows[i][i]
        d *= p
        for j in range(i+1,n):
            factor = rows[j][i]/p
            rows[j] = [x-factor*y for x,y in zip(rows[j],rows[i])]
    return d


def restricted_gram(g, basis):
    """Gram of row coefficient vectors in the specified ambient basis."""
    if not basis:
        return ()
    return matmul(basis, matmul(g, transpose(basis)))


@dataclass(frozen=True)
class RationalStage:
    basis: tuple
    det_squared: F
    quotient_det_squared: F | None
    quotient_rank: int

    @property
    def rank(self):
        return len(self.basis)


def rational_filtration(matrix):
    """Uniformly rescale a rational Gram to call the exact integer solver.

    Scaling the Gram by d shifts all slopes by log(d)/2; it does not
    alter the canonical flag. Undo d^rank for each squared covolume.
    Same supported shapes as canonical_filtration, not a general solver.
    """
    g = _rational_matrix(matrix)
    scale = lcm(*(x.denominator for row in g for x in row))
    integer = tuple(tuple(int(x*scale) for x in row) for row in g)
    return tuple(RationalStage(s.basis, F(s.det_squared,scale**s.rank),
                               None if s.quotient_det_squared is None else
                               s.quotient_det_squared / scale**s.quotient_rank,
                               s.quotient_rank)
                 for s in canonical_filtration(integer))


def pair(u,v):
    """Primal/dual coefficient pairing: the bases themselves are dual."""
    u,v=tuple(u),tuple(v)
    if len(u)!=len(v) or any(type(x) not in (int,F) for x in u+v):
        raise ValueError("Expected equal-rank exact coefficient vectors")
    return sum(native_rational(x)*native_rational(y) for x,y in zip(u,v))


@dataclass(frozen=True)
class DualFiltration:
    gram: tuple
    dual_gram: tuple
    primal: tuple
    dual: tuple
    annihilator_bases: tuple

    def verify(self):
        """Check computed dual flag against annihilators of primal stages.

        Prefix bases are saturated since their full bases are unimodular.
        Annihilation and complementary rank therefore identify the same
        integral sublattice, not just a numerical slope coincidence.
        """
        try:
            # Verify complete, immutable exact records before numerical equality.
            if any(type(x) is not tuple for x in
                   (self.gram,self.dual_gram,self.primal,self.dual,self.annihilator_bases)):
                return False
            n=len(self.gram)
            if (not n or not self.primal or
                    len(self.primal)!=len(self.dual) or
                    len(self.primal)!=len(self.annihilator_bases)):
                return False
            def exact_rows(rows, integral=False):
                return (type(rows) is tuple and all(
                    type(row) is tuple and len(row)==n and
                    all(type(x) in (int,F) and (not integral or F(x).denominator==1)
                        for x in row) for row in rows))
            if not exact_rows(self.gram) or not exact_rows(self.dual_gram):
                return False
            for g,stages in ((self.gram,self.primal),(self.dual_gram,self.dual)):
                if any(type(s) is not RationalStage or not exact_rows(s.basis,True)
                       or type(s.det_squared) not in (int,F)
                       or (s.quotient_det_squared is not None and
                           type(s.quotient_det_squared) not in (int,F))
                       or type(s.quotient_rank) is not int for s in stages):
                    return False
                # A merely reciprocal pair of flags need not be canonical.
                # Replay the supported solver, then retain independent checks.
                if stages != rational_filtration(g):
                    return False
            if any(not exact_rows(ann,True) for ann in self.annihilator_bases):
                return False
            n = len(self.gram)
            if inverse(self.dual_gram) != self.gram:
                return False
            for g, stages in ((self.gram,self.primal),(self.dual_gram,self.dual)):
                if abs(determinant(stages[-1].basis)) != 1:
                    return False
                for i,s in enumerate(stages):
                    if s.basis != stages[-1].basis[:s.rank]:
                        return False
                    if determinant(restricted_gram(g,s.basis)) != s.det_squared:
                        return False
                    if i and s.quotient_det_squared != s.det_squared/stages[i-1].det_squared:
                        return False
            if len(self.primal) != len(self.dual):
                return False
            for p,d,ann in zip(reversed(self.primal), self.dual,self.annihilator_bases):
                if p.rank+d.rank != n or len(ann) != d.rank:
                    return False
                if any(pair(u,v) for u in p.basis for v in d.basis):
                    return False
                if any(pair(u,v) for u in p.basis for v in ann):
                    return False
                if determinant(restricted_gram(self.dual_gram,ann)) != d.det_squared:
                    return False
            return ([(s.quotient_rank,s.quotient_det_squared) for s in self.dual[1:]]
                    == [(s.quotient_rank,1/s.quotient_det_squared)
                        for s in reversed(self.primal[1:])])
        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError,NotImplementedError):
            return False


def dual_filtration(matrix):
    """Independently compute both flags, then construct the annihilator flag.

    If U is the full adapted primal basis (rows), the corresponding dual
    basis has rows U^{-T}. The annihilator of a primal prefix is generated
    by the complementary suffix of that dual basis.
    """
    g = _rational_matrix(matrix)
    h = inverse(g)
    primal, dual = rational_filtration(g), rational_filtration(h)
    adapted_dual = transpose(inverse(primal[-1].basis))
    annihilators = tuple(adapted_dual[s.rank:] for s in reversed(primal))
    result = DualFiltration(g,h,primal,dual,annihilators)
    if not result.verify():
        raise AssertionError("Dual filtration did not match the annihilator flag")
    return result


def nonorthogonal_dual():
    """A rank-two lattice with a non-coordinate short line and fractional quotient."""
    return dual_filtration(((5,7),(7,12)))


def orthogonal_dual():
    return dual_filtration(((1,0,0,0),(0,4,0,0),(0,0,4,0),(0,0,0,16)))


@dataclass(frozen=True)
class ObliqueSplit:
    gram: tuple
    first_norm: F
    complement_norm: F
    inner: F
    quotient_norm: F
    stages: tuple


def oblique_split():
    """A direct sum of groups need not be an orthogonal sum of lattices.

    The basis lines of this semistable rank-two example have norm squared
    two, but the orthogonal projection quotient has norm squared 3/2.
    The chosen flag is not canonical.
    """
    g = ((2,1),(1,2))
    return ObliqueSplit(g,F(g[0][0]),F(g[1][1]),F(g[0][1]),
                        projected_gram(g,1)[0][0],rational_filtration(g))


def adapted_oblique_split():
    """Short primitive line u and a complementary generator v, not perpendicular."""
    g = ((5,7),(7,12))
    basis = ((1,-1),(2,-1))
    h = restricted_gram(g,basis)
    return basis, h, ObliqueSplit(h,h[0][0],h[1][1],h[0][1],
                                 projected_gram(h,1)[0][0],rational_filtration(h))


def _edge_set(term):
    return {(e.source,e.sink) for e in term.operations}


@dataclass
class DualDiamond:
    primal: object
    annihilators: dict
    I: object
    O: object
    C: object
    expanded: object
    compact: object

    def check_inclusions(self, term):
        for a,b in _edge_set(term):
            if a not in self.annihilators or b not in self.annihilators:
                return False
            if not self.annihilators[a] < self.annihilators[b]:
                return False
        return True

    def reversed_from(self, original, dual):
        return (_edge_set(dual) == {(b+"d",a+"d") for a,b in _edge_set(original)}
                and dual.sinks == {a+"d" for a in original.sources}
                and dual.sources == {a+"d" for a in original.sinks})

    def verify(self):
        return (self.primal.verify() and context_equal(self.expanded,self.compact)
                and self.check_inclusions(self.compact)
                and self.reversed_from(self.primal.compact,self.compact))


def dual_diamond():
    """Annihilator duality reverses the equal-slope refinement diamond."""
    p = equal_slope_diamond()
    axes = frozenset(range(1,5))
    ann = {name+"d": axes-node.axes for name,node in p.nodes.items()}
    I,O,C = from_operator(lambda a,b: None)
    expanded = (C("Bd")*C("Pd")*C("Ad")
                + C("Bd")*C("Qd")*C("Ad") + C("Bd")*C("Ad"))
    compact = C("Bd")*(C("Pd","Qd")+I)*C("Ad")
    return DualDiamond(p,ann,I,O,C,expanded,compact)


def main():
    for name,d in (("orthogonal",orthogonal_dual()),("nonorthogonal",nonorthogonal_dual())):
        print(name,"primal:",[(s.rank,s.quotient_det_squared) for s in d.primal])
        print(name,"dual:",[(s.rank,s.quotient_det_squared) for s in d.dual])
        print("annihilator bases:",d.annihilator_bases)
    s=oblique_split()
    print("Oblique flag: complement",s.complement_norm,"quotient",s.quotient_norm)
    _,_,s=adapted_oblique_split()
    print("Adapted flag: complement",s.complement_norm,"quotient",s.quotient_norm)
    d=dual_diamond()
    print("Primal:",d.primal.compact)
    print("Dual:",d.compact,"cost",expression_cost(d.compact))
    for mode in ("plain","intersection","lattice"):
        r=saturate(d.expanded,mode=mode,max_rounds=3,max_nodes=1000)
        assert r.verify() and d.check_inclusions(r.expression)
        print(mode,r.original_cost,"->",r.cost,"nodes",r.created_enodes,
              "proposals",r.proposals,r.stop_reason,r.expression)


if __name__ == "__main__":
    main()
