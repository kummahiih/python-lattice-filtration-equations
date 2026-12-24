"""CCXVII: exact signed local degrees on a fixed rational flag.

Input bases are columns in a common flag chart (the first k coordinate
axes specify each stage). The metric is fixed in that chart. HNF gives
separately adapted bases, not a simultaneous elementary-divisor basis.
No logarithms or floating-point slope comparisons are used.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm

from sympy import Matrix, isprime
from sympy.matrices.normalforms import hermite_normal_form

from .advanced_examples import matmul, projected_gram, transpose
from .coupled_examples import certify_flag, units
from .dual_examples import determinant, inverse, rational_filtration
from .glue_extension import Enlargement, stage_glue
from .transformations import (Lattice, LatticeMap, TransformationDiagram,
                              exact_matrix)


def _prime(p):
    if type(p) is not int or not isprime(p):
        raise ValueError("Expected a prime integer")
    return p


def _valuation(q, p):
    q = F(q)
    if not q:
        raise ValueError("Valuation of zero is not finite")
    a, b = abs(q.numerator), q.denominator
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def _prefix(b, k):
    return tuple(row[:k] for row in b[:k])


def _ranks(ranks, n):
    r = tuple(ranks)
    if (len(r) < 2 or any(type(k) is not int for k in r)
            or r[0] != 0 or r[-1] != n or any(s >= t for s,t in zip(r,r[1:]))):
        raise ValueError("Expected a strictly increasing full flag rank list")
    return r


def _hnf(b):
    """Canonical column basis of a full-rank rational generator matrix."""
    d = lcm(*(x.denominator for row in b for x in row))
    h = hermite_normal_form(Matrix([[int(d*x) for x in row] for row in b]))
    return tuple(tuple(F(int(x), d) for x in row) for row in h.tolist())


def _sum(a,b):
    return _hnf(tuple(x+y for x,y in zip(a,b)))


def _dual(a):
    # Algebraic dual in the dual coordinate chart, not metric dual.
    return transpose(inverse(a))


def _intersection(a,b):
    return _hnf(_dual(_sum(_dual(a), _dual(b))))


def _transport(source, target):
    return matmul(inverse(target), source)


def _index(source, target):
    a = _transport(source, target)
    if any(x.denominator != 1 for row in a for x in row):
        raise ArithmeticError("Not an integral inclusion")
    return int(abs(determinant(a)))


def _gram(b,g):
    return matmul(transpose(b),matmul(g,b))


def _diag(values):
    return tuple(tuple(x if i==j else 0 for j in range(len(values)))
                 for i,x in enumerate(values))


def _differences(values):
    return tuple(b-a for a,b in zip(values,values[1:]))


@dataclass(frozen=True)
class ExponentLedger:
    prime: int
    ranks: tuple
    left: tuple
    right: tuple
    intersection: tuple
    union_sum: tuple
    cumulative: tuple
    graded: tuple
    left_indices: tuple
    right_indices: tuple


def exponent_ledger(p, a, b, ranks):
    """Powers p^a and p^b; gain from left to right is a-b."""
    p = _prime(p)
    a,b = tuple(a),tuple(b)
    if not a or len(a)!=len(b) or any(type(x) is not int for x in a+b):
        raise ValueError("Expected equally long nonempty integer exponent lists")
    r = _ranks(ranks,len(a))
    k = tuple(max(x,y) for x,y in zip(a,b))
    j = tuple(min(x,y) for x,y in zip(a,b))
    u = tuple(sum(x-y for x,y in zip(a[:s], b[:s])) for s in r)
    return ExponentLedger(p,r,a,b,k,j,u,_differences(u),
                          tuple(p**sum(x-y for x,y in zip(k[:s],a[:s])) for s in r),
                          tuple(p**sum(x-y for x,y in zip(k[:s],b[:s])) for s in r))


@dataclass(frozen=True)
class LocalComparison:
    prime: int
    ranks: tuple
    metric: tuple
    left: tuple
    right: tuple
    intersection: tuple
    union_sum: tuple
    left_indices: tuple  # [L_i : K_i]
    right_indices: tuple # [M_i : K_i]
    sum_defects: tuple   # [(L+M)_i : L_i+M_i]
    cumulative: tuple    # signed v_p([M_i:K_i]/[L_i:K_i])
    left_quotients: tuple # projected squared determinants
    right_quotients: tuple

    @property
    def graded(self):
        return _differences(self.cumulative)

    @property
    def ratios(self):
        """Global covolume ratios left/right at each stage, not just p-parts."""
        return tuple(F(b,a) for a,b in zip(self.left_indices,self.right_indices))

    @property
    def grade_ratios(self):
        return tuple(b/a for a,b in zip(self.ratios,self.ratios[1:]))

    @property
    def one_prime(self):
        """The actual lattices agree away from p, not just determinant ratio."""
        p = self.prime
        return all(x == p**_valuation(x,p) for x in
                   (self.left_indices[-1],self.right_indices[-1]))

    def diagram(self, stage):
        """A typed intersection/sum square for a positive STAGE INDEX.

        Top is the generated sum of the two sections, NOT necessarily the
        section of the global sum. All arrows are actual inclusions.
        """
        if type(stage) is not int or not 1<=stage<len(self.ranks):
            raise ValueError("Expected a positive stage index")
        k = self.ranks[stage]
        a,b,c = (_prefix(x,k) for x in (self.left,self.right,self.intersection))
        j = _sum(a,b)
        bases = dict(K=c,L=a,M=b,J=j)
        g = _prefix(self.metric,k)
        nodes = {name:Lattice(name,_gram(v,g)) for name,v in bases.items()}
        arrows = tuple(LatticeMap(nodes[x],nodes[y],_transport(bases[x],bases[y]))
                       for x,y in (("K","L"),("K","M"),("L","J"),("M","J")))
        if not all(x.is_isometric_embedding for x in arrows):
            raise ArithmeticError("Metric transport failed")
        d = TransformationDiagram(arrows)
        c,o = d.C,d.O
        term = o*(c("K")*c("L","M")*c("J"))*o
        if not d.check_commutes(term):
            raise ArithmeticError("Inclusion square did not commute")
        return d,term

    def primary_stage_orders(self, *, max_order=100_000):
        """Independent CCXVI enumeration in the common intersection chart.

        Returns actual p-primary orders for K_i -> L_i and K_i -> M_i.
        The enumeration budget bounds the whole glue order, not p-part.
        """
        p,n = self.prime,len(self.metric)
        k = Lattice("K",_gram(self.intersection,self.metric))
        results = []
        for name,b in (("L",self.left),("M",self.right)):
            e = Enlargement.from_basis(k,name,_transport(b,self.intersection))
            d = e.denominator
            power = p**_valuation(d,p)
            orders = tuple(sum(all(power*x % d == 0 for x in v)
                               for v in stage_glue(e,units(n)[:s],d,max_order=max_order))
                           for s in self.ranks)
            results.append(orders)
        return tuple(results)

    def inherited_flags(self):
        """Exact rank-one/two block certificates, including negative outcomes."""
        return tuple(certify_flag(_gram(b,self.metric),units(len(b)),self.ranks)
                     for b in (self.left,self.right))

    def canonical_flags(self):
        """Direct solver, supported shapes only; returned bases in ambient chart."""
        return tuple(tuple(matmul(s.basis,transpose(b)) if s.rank else ()
                           for s in rational_filtration(_gram(b,self.metric)))
                     for b in (self.left,self.right))


def compare_local(gram, left, right, prime, ranks):
    """Exact relative index and covolume ledger; no simultaneous adaptation assumed.

    Basis matrices must be square, invertible and exact. Their columns
    are in the same flag chart. General rational changes are allowed;
    one_prime distinguishes true p-only changes from a local component.
    Intended for small inputs; no polynomial runtime or bit bound claimed.
    """
    p = _prime(prime)
    g = Lattice("ambient",gram).gram
    n = len(g)
    r = _ranks(ranks,n)
    bases = tuple(exact_matrix(b,n,n) for b in (left,right))
    if any(not determinant(b) for b in bases):
        raise ValueError("Expected invertible rational basis matrices")
    a,b = map(_hnf,bases)
    for x,y in zip(bases,(a,b)):
        if _index(x,y)!=1 or _index(y,x)!=1:
            raise ArithmeticError("HNF changed the lattice")
    k,j = _intersection(a,b),_sum(a,b)
    li,ri,defects = [1],[1],[1]
    for s in r[1:]:
        x,y,z,t = (_prefix(v,s) for v in (a,b,k,j))
        local_sum = _sum(x,y)
        li.append(_index(z,x))
        ri.append(_index(z,y))
        defects.append(_index(local_sum,t))
        if _index(x,local_sum)!=ri[-1] or _index(y,local_sum)!=li[-1]:
            raise ArithmeticError("Intersection/sum index identity failed")
    def quotients(v):
        h = _gram(v,g)
        return tuple(determinant(projected_gram(_prefix(h,t),s))
                     for s,t in zip(r,r[1:]))
    result = LocalComparison(p,r,g,a,b,k,j,tuple(li),tuple(ri),tuple(defects),
                             tuple(_valuation(F(y,x),p) for x,y in zip(li,ri)),
                             quotients(a),quotients(b))
    if any(x!=q*q*y for x,y,q in zip(result.left_quotients,result.right_quotients,
                                     result.grade_ratios)):
        raise ArithmeticError("Projected determinant and index ledger disagree")
    return result


def compare_exponents(gram, p, a, b, ranks):
    """Check the shared diagonal exponent ledger by actual rational HNF transport."""
    e = exponent_ledger(p,a,b,ranks)
    v = compare_local(gram,_diag(tuple(F(p)**x for x in e.left)),
                      _diag(tuple(F(p)**x for x in e.right)),p,e.ranks)
    if ((v.cumulative,v.left_indices,v.right_indices,v.graded) !=
            (e.cumulative,e.left_indices,e.right_indices,e.graded) or not v.one_prime):
        raise ArithmeticError("Exponent and rational basis calculations disagree")
    return v


def main():
    metric = ((2,1),(1,5))
    for a,b in (((0,0),(-1,-1)),((0,1),(1,-1)),((1,-1),(0,0))):
        c = compare_exponents(metric,2,a,b,(0,1,2))
        d,t = c.diagram(2)
        print(a,b,c.cumulative,c.graded,c.grade_ratios,d.check_commutes(t))
    # Stage sums can miss points that appear by cancellation in the global sum.
    c = compare_local(((1,0),(0,1)),((2,0),(0,1)),((2,1),(0,1)),2,(0,1,2))
    print("same local degree, stage sum defect:",c.cumulative,c.sum_defects)


if __name__ == "__main__":
    main()
