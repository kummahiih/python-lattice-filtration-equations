"""CVII: small first-minimum certificates, without a polygon or exterior powers."""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_rational
from itertools import islice
from math import ceil
from .transformations import Lattice,identity_matrix
from .euclidean_minima import distance_squared
from .geometric_certificates import form_order
from .length_refinement import quadratic_content
from .symbolic_shortest_vector import symbolic_vector_candidates,_best


def _validate(L,vector,max_entries):
    if (type(L) is not Lattice or not 1<=L.rank<=12
            or type(max_entries) is not int or not 1<=max_entries<=4096
            or L.rank**2>max_entries):
        raise ValueError("Invalid rank or entry budget")
    v = tuple(islice(vector,L.rank+1))
    if len(v)!=L.rank or any(type(a) is not int for a in v) or not any(v):
        raise ValueError("Expected a nonzero integral vector")
    return v


def _scaled_identity(n,t):
    return tuple(tuple(t*x for x in row) for row in identity_matrix(n))


@dataclass(frozen=True)
class FirstMinimumCertificate:
    lattice: Lattice
    vector: tuple
    scale: F | None = None

    def __post_init__(self):
        object.__setattr__(self,"vector",_validate(self.lattice,self.vector,4096))

    def check(self,*,max_entries=4096):
        """Recompute a global lower bound and the attained vector upper bound.

        The norm grid alone gives delta. If tI <= G, every integral
        vector other than a signed unit has squared coordinate norm >=2.
        Thus min(min diag G,2t) is also a global lower bound.
        """
        L = self.lattice
        v = _validate(L,self.vector,max_entries)
        delta = quadratic_content(L)
        q = distance_squared(L,v,(0,)*L.rank)
        lower = delta
        if self.scale is not None:
            t = native_rational(self.scale)
            if type(t) not in (int,F) or t<=0:
                raise ValueError("Expected positive exact scale")
            if not form_order(_scaled_identity(L.rank,t),L.gram,max_entries=max_entries):
                raise ValueError("Scale does not satisfy metric inequality")
            raw = min(2*t,min(L.gram[i][i] for i in range(L.rank)))
            lower = max(lower,delta*ceil(raw/delta))
        if lower>q:
            raise ArithmeticError("Lower bound exceeds attained norm")
        return lower,q

    @property
    def exact(self):
        lo,hi = self.check()
        return lo==hi

    def verify(self,*,max_entries=4096):
        try:
            self.check(max_entries=max_entries)
            return True
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False


def first_minimum_certificate(lattice,vector,*,max_entries=4096):
    """Propose at most one PSD scale; if it fails, keep the grid bound.

    This is sufficient evidence, not a general shortest-vector solver.
    """
    v = _validate(lattice,vector,max_entries)
    q = distance_squared(lattice,v,(0,)*lattice.rank)
    delta = quadratic_content(lattice)
    t = None
    if q>delta:
        target = min(q,min(lattice.gram[i][i] for i in range(lattice.rank)))/2
        if form_order(_scaled_identity(lattice.rank,target),lattice.gram,max_entries=max_entries):
            t = target
    c = FirstMinimumCertificate(lattice,v,t)
    c.check(max_entries=max_entries)
    return c


@dataclass(frozen=True)
class LightweightVectorResult:
    lattice: Lattice
    candidates: tuple
    selected: str
    vector: tuple
    certificate: FirstMinimumCertificate

    def check(self,*,max_entries=4096):
        L = self.lattice
        if type(L) is not Lattice or not 2<=L.rank<=4:
            raise ValueError("Expected illustrated rank 2 through 4 lattice")
        q,a,v = _best(L,self.candidates)
        if (type(self.selected) is not str or type(self.vector) is not tuple
                or any(type(x) is not int for x in self.vector)
                or (a,v)!=(self.selected,self.vector)):
            raise ValueError("Selected vector is not the least proposal")
        if (type(self.certificate) is not FirstMinimumCertificate
                or self.certificate.lattice!=L or self.certificate.vector!=v):
            raise ValueError("Incompatible rank-one evidence")
        lo,hi = self.certificate.check(max_entries=max_entries)
        if hi!=q:
            raise ArithmeticError("Incompatible attained norm")
        return lo,hi

    @property
    def exact(self):
        lo,hi = self.check()
        return lo==hi

    def verify(self,*,max_entries=4096):
        try:
            self.check(max_entries=max_entries)
            return True
        except (ValueError,TypeError,ArithmeticError,AttributeError,KeyError):
            return False


def lightweight_shortest_vector(lattice,labels,term,*,max_entries=4096):
    candidates = symbolic_vector_candidates(lattice,labels,term)
    _,a,v = _best(lattice,candidates)
    proof = first_minimum_certificate(lattice,v,max_entries=max_entries)
    result = LightweightVectorResult(lattice,candidates,a,v,proof)
    result.check(max_entries=max_entries)
    return result


def main():
    from category_equations import from_operator
    _,_,C = from_operator(lambda a,b:None)
    term = C("+a")*C("a")+C("+b")*C("b")+C("+a","-b")*C("difference")
    L = Lattice("shared",((101,100),(100,101)))
    result = lightweight_shortest_vector(L,("a","b"),term)
    print("first squared minimum interval:",*result.check(),"exact:",result.exact)
    assert result.exact and result.verify()


if __name__=="__main__":
    main()
