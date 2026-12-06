"""Discover compositional deduction premises in a supplied Gram kernel.

Only the target metric and declared frame enter relation discovery.
Observed graph edges enter later, when the chosen premises are decoded.
Sparse basis selection is bounded and heuristic, not lattice reduction
or a shortest-vector/canonical-filtration certificate.
"""
from dataclasses import dataclass
from itertools import combinations, product
from math import gcd, lcm

from sympy import Matrix, eye

from .compositional_deduction import Deduction, deduce, relation_block
from .graph_completion import _frame, framed_gram
from .semantics import context_equal
from .transformations import Lattice, LatticeMap


def _metric(gram,regularizer):
    target = tuple(tuple(row) for row in gram)
    n = len(target)
    if (type(regularizer) is not int or regularizer<=0 or not n
            or any(len(row)!=n or any(type(x) is not int for x in row) for row in target)
            or any(target[i][j]!=target[j][i] for i in range(n) for j in range(n))):
        raise ValueError("Expected a symmetric integral regularized Gram")
    h = Matrix(target)-regularizer*eye(n)
    if h.is_positive_semidefinite is not True:
        raise ValueError("Unregularized Gram must be positive semidefinite")
    return target,h


def _rank(rows):
    return int(Matrix(rows).rank()) if rows else 0


def _primitive(v):
    divisor = gcd(*v)
    if not divisor:
        raise ValueError("Expected nonzero vector")
    if next(x for x in v if x)<0:
        divisor = -divisor
    return tuple(x//divisor for x in v),divisor


def _basis(h):
    out = []
    for v in h.nullspace():
        factor = lcm(*(int(x.q) for x in v))
        c,_ = _primitive(tuple(int(factor*x) for x in v))
        out.append(c)
    return tuple(out)


@dataclass(frozen=True)
class KernelRelation:
    coefficients: tuple
    weights: tuple
    divisor: int
    norm: int

    @property
    def support(self):
        return sum(x!=0 for x in self.coefficients)

    @property
    def squared_length(self):
        return sum(x*x for x in self.coefficients)

    def verify(self,basis,gram,regularizer):
        c = self.coefficients
        if (type(c) is not tuple or type(self.weights) is not tuple
                or type(self.norm) is not int or type(regularizer) is not int or regularizer<=0
                or not gram or any(len(row)!=len(gram) or any(type(x) is not int for x in row)
                                   for row in gram)
                or any(len(row)!=len(gram) or any(type(x) is not int for x in row)
                       for row in basis)
                or len(c)!=len(gram) or len(self.weights)!=len(basis)
                or type(self.divisor) is not int or not self.divisor
                or any(type(x) is not int for x in c+self.weights)
                or not any(c) or gcd(*c)!=1 or next(x for x in c if x)<0):
            return False
        if any(self.divisor*x!=sum(w*b[i] for w,b in zip(self.weights,basis))
               for i,x in enumerate(c)):
            return False
        return (all(sum(g*x for g,x in zip(row,c))==regularizer*c[i]
                    for i,row in enumerate(gram))
                and self.norm==sum(x*g*y for x,row in zip(c,gram)
                                   for g,y in zip(row,c))
                ==regularizer*self.squared_length)


def _relation(basis,weights,regularizer):
    v = tuple(sum(w*b[i] for w,b in zip(weights,basis))
              for i in range(len(basis[0])))
    c,d = _primitive(v)
    return KernelRelation(c,weights,d,regularizer*sum(x*x for x in c))


def _weight_patterns(rank,radius):
    """Enumerate by support size; sign reversal is redundant.

    Raw basis lines are included separately. This enumeration is of a
    bounded coefficient box in that particular basis, not all primitive
    kernel vectors in a norm ball or all integral kernel generators.
    """
    nonzero = tuple(range(-radius,0))+tuple(range(1,radius+1))
    for size in range(2,rank+1):
        for support in combinations(range(rank),size):
            for first in range(1,radius+1):
                for rest in product(nonzero,repeat=size-1):
                    w = [0]*rank
                    for i,x in zip(support,(first,)+rest):
                        w[i] = x
                    yield tuple(w)


def _key(v):
    # A shorter support is preferred to a smaller norm: this is a
    # readability heuristic, not a geometric optimality assertion.
    return v.support,v.squared_length,v.coefficients


@dataclass(frozen=True)
class KernelDiscovery:
    gram: tuple
    regularizer: int
    basis: tuple
    raw: tuple
    candidates: tuple
    sparse: tuple
    examined: int
    exhausted: bool
    radius: int
    max_combinations: int

    def verify(self):
        """Check exact geometry, provenance and rational spanning.

        Does not certify an optimal sparse basis outside the enumerated
        candidate set, nor generation of the full integral kernel lattice.
        """
        try:
            if (type(self.gram) is not tuple or any(type(row) is not tuple for row in self.gram)
                    or type(self.basis) is not tuple or any(type(row) is not tuple
                       or any(type(x) is not int for x in row) for row in self.basis)
                    or any(type(x) is not tuple for x in (self.raw,self.candidates,self.sparse))
                    or any(type(v) is not KernelRelation for v in self.raw+self.candidates+self.sparse)
                    or type(self.examined) is not int or type(self.exhausted) is not bool
                    or type(self.radius) is not int or not 1<=self.radius<=16
                    or type(self.max_combinations) is not int or self.max_combinations<0):
                return False
            _,h = _metric(self.gram,self.regularizer)
            d = len(self.basis)
            if (self.basis!=_basis(h) or d!=len(self.gram)-h.rank()
                    or _rank(self.basis)!=d
                    or tuple(x.coefficients for x in self.raw)!=self.basis
                    or not 0<=self.examined<=self.max_combinations
                    or len({x.coefficients for x in self.candidates})!=len(self.candidates)
                    or not all(x in self.candidates for x in self.raw+self.sparse)
                    or not all(x.verify(self.basis,self.gram,self.regularizer)
                               for x in self.raw+self.candidates+self.sparse)):
                return False
            if (self.raw,self.candidates,self.examined,self.exhausted)!=_search(self.basis,self.regularizer,self.radius,self.max_combinations):
                return False
            return (len(self.sparse)==d and
                    _rank(tuple(x.coefficients for x in self.sparse))==d
                    and self.sparse==_select(self.candidates,d))

        except (ValueError,TypeError,AttributeError,IndexError,ArithmeticError):
            return False


def _select(candidates,dimension):
    chosen = []
    for v in sorted(candidates,key=_key):
        if _rank(tuple(x.coefficients for x in chosen+[v]))>len(chosen):
            chosen.append(v)
        if len(chosen)==dimension:
            break
    return tuple(chosen)


def _search(basis,regularizer,radius,max_combinations):
    d = len(basis)
    raw = tuple(_relation(basis,tuple(int(i==j) for j in range(d)),regularizer)
                for i in range(d))
    candidates = {v.coefficients:v for v in raw}
    examined,exhausted = 0,True
    for w in _weight_patterns(d,radius):
        if examined>=max_combinations:
            exhausted = False
            break
        examined += 1
        v = _relation(basis,w,regularizer)
        candidates.setdefault(v.coefficients,v)
    return raw,tuple(candidates.values()),examined,exhausted


def discover_kernel(gram,regularizer=1,*,radius=2,max_combinations=128):
    """Bounded sparse integer combination search on the rational kernel.

    Retain the exact raw basis even when the combination budget is zero.
    Count every examined combination, including duplicates. Exhausted
    means the requested coefficient box was exhausted, not a complete
    search of the integral kernel. Select a rational spanning basis
    greedily by support, squared Euclidean length and lexicographic order.
    """
    target,h = _metric(gram,regularizer)
    if (type(radius) is not int or not 1<=radius<=16
            or type(max_combinations) is not int or max_combinations<0):
        raise ValueError("Invalid kernel combination budget")
    basis = _basis(h)
    d = len(basis)
    raw,candidates,examined,exhausted = _search(basis,regularizer,radius,max_combinations)
    result = KernelDiscovery(target,regularizer,basis,raw,candidates,
                             _select(candidates,d),examined,exhausted,radius,max_combinations)
    if not result.verify():
        raise AssertionError("Kernel discovery certificate failed")
    return result


@dataclass(frozen=True)
class GramProgram:
    original: object
    rows: tuple
    columns: tuple
    unknown: tuple
    discovery: KernelDiscovery
    mode: str
    deduction: object
    status: str
    actual_gram: tuple | None = None

    @property
    def selected(self):
        if self.mode=="raw":
            return self.discovery.raw
        if self.mode in ("pool","adaptive"):
            return tuple(sorted(self.discovery.candidates,key=_key))
        return self.discovery.sparse

    @property
    def metric_basis(self):
        # The pool contains redundant constraints. Only independent
        # coefficient columns define the positive-rank metric inclusion.
        return self.discovery.raw if self.mode=="raw" else self.discovery.sparse

    @property
    def result(self):
        return self.deduction.result if self.status=="verified" else None

    def verify(self):
        """Check the claimed outcome; a stalled prefix is inconclusive.

        Any graph realizing the full Gram satisfies every selected
        kernel relation. A rational spanning basis preserves all kernel
        constraints, even if it is not an integral lattice basis.
        """
        if (type(self.discovery) is not KernelDiscovery
                or self.mode not in ("raw","sparse","pool","adaptive")
                or not self.discovery.verify()):
            return False
        g,r = self.discovery.gram,self.discovery.regularizer
        if len(g)!=len(self.rows):
            return False
        known = tuple(i for i,u in enumerate(self.rows) if u not in self.unknown)
        partial = framed_gram(self.original,self.rows,self.columns,r)
        compatible = all(partial[i][j]==g[i][j] for i in known for j in known)
        if not compatible:
            return (self.status=="inconsistent_known_block" and self.deduction is None
                    and self.actual_gram is None)
        d = self.deduction
        if (type(d) is not Deduction or not context_equal(d.original,self.original)
                or (d.rows,d.columns,d.unknown)!=(self.rows,self.columns,self.unknown)
                or tuple(p.coefficients for p in d.premises)!=tuple(v.coefficients for v in self.selected)
                or any(any(p.residual) for p in d.premises)):
            return False
        if d.status=="infeasible":
            return self.status=="infeasible" and d.verify_conflict() and self.actual_gram is None
        if d.status=="stalled":
            return self.status=="stalled" and d.verify_prefix() and self.actual_gram is None
        if not d.verify():
            return False
        actual = framed_gram(d.result,self.rows,self.columns,r)
        return (actual==self.actual_gram and
                self.status==("verified" if actual==g else "inconsistent_gram"))

    def metric_certificate(self):
        if self.status!="verified" or not self.verify():
            raise ValueError("Expected a verified Gram program")
        if self.mode not in ("pool","adaptive"):
            return relation_block(self.deduction,self.discovery.regularizer)
        c = tuple(v.coefficients for v in self.metric_basis)
        r = self.discovery.regularizer
        h = tuple(tuple(r*sum(x*y for x,y in zip(a,b)) for b in c) for a in c)
        matrix = tuple(tuple(v[i] for v in c) for i in range(len(self.rows)))
        mapping = LatticeMap(Lattice("kernel-basis",h),Lattice("frame",self.actual_gram),matrix)
        if not mapping.is_isometric_embedding:
            raise AssertionError("Independent kernel basis metric failed")
        return mapping


def program_from_gram(term,rows,columns,unknown,gram,regularizer=1,*,
                      mode="sparse",radius=2,max_combinations=128,
                      max_local_unknown=2,eliminate=False,compact=False):
    """Discover premises, schedule category deductions, check the full Gram.

    The default disables the existing elimination fallback to isolate the
    effect of basis selection; callers can enable it independently.
    Pool mode retains all certified candidates, sorted by support and
    length, and the scheduler reconsiders their availability after each
    successful deduction. This is a fixed pool, not a dynamic search for
    new relations. Adaptive mode uses the identical pool but compares
    actual uniquely decoded category expressions after each prefix.
    No successful graph is exposed on stalled/inconsistent
    cases. Compact synthesis is independently opt-in for matched controls.
    """
    rows,columns,unknown,_ = _frame(term,rows,columns,unknown)
    if mode not in ("raw","sparse","pool","adaptive"):
        raise ValueError("Expected raw, sparse, pool or adaptive kernel mode")
    # Raw control performs no combination search.
    discovery = discover_kernel(gram,regularizer,radius=radius,
                                max_combinations=0 if mode=="raw" else max_combinations)
    if len(discovery.gram)!=len(rows):
        raise ValueError("Gram dimension must match row frame")
    known = tuple(i for i,u in enumerate(rows) if u not in unknown)
    partial = framed_gram(term,rows,columns,regularizer)
    args = (term,rows,columns,unknown,discovery,mode)
    if any(partial[i][j]!=discovery.gram[i][j] for i in known for j in known):
        out = GramProgram(*args,None,"inconsistent_known_block")
    else:
        selected = (discovery.raw if mode=="raw" else
                    tuple(sorted(discovery.candidates,key=_key)) if mode in ("pool","adaptive") else
                    discovery.sparse)
        d = deduce(term,rows,columns,unknown,tuple(v.coefficients for v in selected),
                   max_local_unknown=max_local_unknown,eliminate=eliminate,
                   adaptive=mode=="adaptive",compact=compact)
        if d.status=="unique":
            actual = framed_gram(d.result,rows,columns,regularizer)
            out = GramProgram(*args,d,"verified" if actual==discovery.gram else "inconsistent_gram",actual)
        else:
            out = GramProgram(*args,d,d.status)
    if not out.verify():
        raise AssertionError("Gram program verification failed")
    return out
