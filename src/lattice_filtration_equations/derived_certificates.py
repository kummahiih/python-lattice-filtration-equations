"""C: replayable degree-polygon proofs under duality and subquotients.

Derived bounds are not independently supplied dense integral-form witnesses.
Every check starts from raw dense or factored witnesses and replays the
specific volume identities, with exact geometric and arithmetic checks.
"""
from dataclasses import dataclass,replace
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import islice
from .transformations import (
    Lattice,LatticeMap,Quotient,identity_matrix,matmul,transpose,prefix_quotient,
)
from .dual_examples import determinant,inverse,restricted_gram
from .geometric_certificates import IntegralFormWitness,_certify_polygon,_power_product
from .certified_geometry import GeometryWitness
from .factored_certificates import FactoredForm,certify_factored_polygon


def _exact(value):
    if type(value) not in (int,F):
        raise ValueError("Expected exact rational value")
    return native_fraction(value)


def _basis(lattice,rows):
    n = lattice.rank
    B = tuple(tuple(map(_exact,islice(row,n+1))) for row in islice(rows,n+1))
    if len(B) != n or any(len(row) != n for row in B):
        raise ValueError("Wrong adapted basis shape")
    if any(x.denominator != 1 for row in B for x in row) or abs(determinant(B)) != 1:
        raise ValueError("Expected integral unimodular adapted basis")
    return B


@dataclass(frozen=True)
class SubquotientGeometry:
    """Typed inclusion of the upper prefix, then its integral quotient.

    The orthogonal lift in quotient is rational, not an integral lattice map.
    """
    inclusion: LatticeMap
    quotient: Quotient

    @property
    def lattice(self):
        return self.quotient.map.target


def subquotient_geometry(lattice,adapted_rows,a,b):
    if not isinstance(lattice,Lattice) or not 1 <= lattice.rank <= 64:
        raise ValueError("Expected lattice rank from 1 to 64")
    if type(a) is not int or type(b) is not int or not 0 <= a < b <= lattice.rank:
        raise ValueError("Expected nonzero subquotient rank")
    B = _basis(lattice,adapted_rows)
    W = Lattice(lattice.name+":prefix:"+str(b),restricted_gram(lattice.gram,B[:b]))
    inclusion = LatticeMap(W,lattice,transpose(B[:b]))
    if a:
        q = prefix_quotient(W,a,lattice.name+":quotient:"+str(a)+":"+str(b))
    else:
        I = identity_matrix(b)
        q = Quotient(LatticeMap.identity(W),I,I)
    if not inclusion.is_isometric_embedding or not q.verify():
        raise ArithmeticError("Subquotient metric or map check failed")
    return SubquotientGeometry(inclusion,q)


@dataclass(frozen=True)
class RankBound:
    """Derived universal lower bound V^exponent >= 1/bound.

    A record alone is not evidence; obtain it by checking a PolygonProof.
    """
    grade: int
    exponent: int
    bound: F

    @property
    def determinant_power_lower(self):
        return 1/self.bound


@dataclass(frozen=True)
class PolygonState:
    lattice: Lattice
    adapted_rows: tuple
    ranks: tuple
    determinants: tuple
    slack_factor: F
    bounds: tuple

    @property
    def exact(self):
        return self.slack_factor == 1

    @property
    def density_squared(self):
        return 1/self.determinants[-1]


def _state(lattice,B,certificate):
    return PolygonState(lattice,B,certificate.ranks,certificate.determinants,
                        certificate.slack_factor,tuple(
                            RankBound(w.grade,w.exponent,w.bound) for w in certificate.forms))


def _derived(lattice,B,ranks,expected,bounds,slack,*,max_entries,max_bits):
    """Internal use only, after deriving all rank bounds from a checked premise."""
    B = _basis(lattice,B)
    # Rank one has no interior degree points; its endpoint suffices.
    if lattice.rank == 1:
        if ranks != (0,1) or bounds or expected != (F(1),lattice.det_squared):
            raise ArithmeticError("Invalid rank-one derived ledger")
        return PolygonState(lattice,B,ranks,expected,slack,())
    # No public entry point accepts RankBound records as raw witnesses.
    # This identity callback consumes only theorem-derived bounds in replay.
    certificate = _certify_polygon(lattice,B,ranks,bounds,slack_factor=slack,
                                   max_entries=max_entries,max_bits=max_bits,
                                   witness_type=RankBound,verify_form=lambda L,w,**kw:w)
    if certificate.determinants != expected:
        raise ArithmeticError("Derived volume identity failed")
    return _state(lattice,B,certificate)


def _dual(p,*,max_entries,max_bits):
    n = p.lattice.rank
    D = p.determinants[-1]
    L = p.lattice.dual()
    B = tuple(reversed(transpose(inverse(p.adapted_rows))))
    r = tuple(n-k for k in reversed(p.ranks))
    V = tuple(v/D for v in reversed(p.determinants))
    bounds = tuple(RankBound(n-w.grade,w.exponent,
                             _power_product(((w.bound,1),(D,w.exponent)),max_bits))
                   for w in reversed(p.bounds))
    # Algebraic pairing, not metric orthogonality in primal coordinates.
    pairing = matmul(p.adapted_rows,transpose(B))
    if pairing != tuple(tuple(F(i+j==n-1) for j in range(n)) for i in range(n)):
        raise ArithmeticError("Dual adapted basis does not annihilate the prefixes")
    return _derived(L,B,r,V,bounds,p.slack_factor,max_entries=max_entries,max_bits=max_bits)


def _subquotient(p,a,b,*,max_entries,max_bits):
    if type(a) is not int or type(b) is not int or a not in p.ranks or b not in p.ranks or a >= b:
        raise ValueError("Subquotient endpoints must be increasing supplied flag ranks")
    geom = subquotient_geometry(p.lattice,p.adapted_rows,a,b)
    L = geom.lattice
    A = p.determinants[p.ranks.index(a)]
    r = tuple(k-a for k in p.ranks if a <= k <= b)
    V = tuple(v/A for k,v in zip(p.ranks,p.determinants) if a <= k <= b)
    bounds = tuple(RankBound(w.grade-a,w.exponent,
                             _power_product(((w.bound,1),(A,w.exponent)),max_bits))
                   for w in p.bounds if a < w.grade < b)
    return _derived(L,identity_matrix(b-a),r,V,bounds,p.slack_factor,
                    max_entries=max_entries,max_bits=max_bits)


def _isometry(p,mapping,*,max_entries,max_bits):
    if (not isinstance(mapping,LatticeMap) or mapping.source != p.lattice
            or not mapping.is_isometric_isomorphism):
        raise ValueError("Expected compatible integral isometry")
    return _derived(mapping.target,matmul(p.adapted_rows,transpose(mapping.matrix)),
                    p.ranks,p.determinants,p.bounds,p.slack_factor,
                    max_entries=max_entries,max_bits=max_bits)


@dataclass(frozen=True)
class PolygonProof:
    """Raw dense or factored root plus an immutable bounded derivation tape.

    The only public proof constructor requires actual form witnesses.
    A PolygonState or RankBound cannot be used as root evidence.
    Operations append proof instructions; check() replays every premise.
    Finite level labels are deliberately outside this certificate type.
    """
    lattice: Lattice
    adapted_rows: tuple
    ranks: tuple
    forms: tuple
    slack_factor: F = F(1)
    steps: tuple = ()

    def __post_init__(self):
        if not isinstance(self.lattice,Lattice) or not 2 <= self.lattice.rank <= 64:
            raise ValueError("Expected root lattice rank from 2 to 64")
        n = self.lattice.rank
        object.__setattr__(self,"adapted_rows",_basis(self.lattice,self.adapted_rows))
        ranks = tuple(islice(self.ranks,n+2))
        if len(ranks) > n+1 or any(type(k) is not int for k in ranks):
            raise ValueError("Invalid root ranks")
        object.__setattr__(self,"ranks",ranks)
        object.__setattr__(self,"slack_factor",_exact(self.slack_factor))
        forms = tuple(islice(self.forms,n))
        if len(forms) != n-1:
            raise ValueError("Expected every interior root form")
        if all(type(w) is IntegralFormWitness for w in forms):
            forms = GeometryWitness(self.lattice,self.adapted_rows,ranks,forms,
                                    self.slack_factor).forms
        elif all(type(w) is FactoredForm for w in forms):
            if any(w.lattice != self.lattice for w in forms):
                raise ValueError("Factored root witness belongs to another lattice")
            forms = tuple(sorted(forms,key=lambda w:w.grade))
        else:
            raise ValueError("Root requires all dense or all factored raw forms")
        object.__setattr__(self,"forms",forms)
        steps = tuple(islice(self.steps,65))
        if len(steps) > 64:
            raise ValueError("Derivation step budget exceeded")
        for s in steps:
            if type(s) is not tuple or not s or not (
                s == ("dual",) or (s[0]=="subquotient" and len(s)==3
                                   and type(s[1]) is int and type(s[2]) is int)
                or (s[0]=="isometry" and len(s)==2 and isinstance(s[1],LatticeMap))):
                raise ValueError("Invalid derivation instruction")
        object.__setattr__(self,"steps",steps)

    def dual(self):
        return replace(self,steps=self.steps+(("dual",),))

    def subquotient(self,a,b):
        return replace(self,steps=self.steps+(("subquotient",a,b),))

    def transport(self,mapping):
        return replace(self,steps=self.steps+(("isometry",mapping),))

    def check(self,*,max_entries=4096,max_bits=1_000_000):
        if type(self.forms[0]) is FactoredForm:
            cert = certify_factored_polygon(self.lattice,self.adapted_rows,self.ranks,self.forms,
                                            slack_factor=self.slack_factor,max_entries=max_entries,
                                            max_bits=max_bits)
        else:
            cert = GeometryWitness(self.lattice,self.adapted_rows,self.ranks,self.forms,
                                   self.slack_factor).check(max_entries=max_entries,max_bits=max_bits)
        p = _state(self.lattice,self.adapted_rows,cert)
        budget = dict(max_entries=max_entries,max_bits=max_bits)
        for step in self.steps:
            if step[0]=="dual":
                p = _dual(p,**budget)
            elif step[0]=="subquotient":
                p = _subquotient(p,*step[1:],**budget)
            else:
                p = _isometry(p,step[1],**budget)
        return p


def main():
    L = Lattice("diagonal",((1,0,0),(0,4,0),(0,0,9)))
    I = identity_matrix(3)
    w = (FactoredForm(L,1,4,1,I),FactoredForm(L,2,4,F(1,4),I))
    p = PolygonProof(L,I,(0,1,2,3),w)
    print("primal:",p.check().determinants)
    print("dual:",p.dual().check().determinants)
    print("quotient:",p.subquotient(1,3).check().determinants)
    assert p.dual().dual().check().determinants == p.check().determinants


if __name__ == "__main__":
    main()
