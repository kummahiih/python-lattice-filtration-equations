"""CII: bounded classical Euclidean minima and closest-point certificates.

Coordinates are in a supplied rational Gram basis. No graph-hop cost,
cryptographic instance construction, or quantum procedure is involved.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import islice,product
from math import isqrt,prod
from .transformations import Lattice
from .dual_examples import inverse
from .derived_certificates import PolygonProof
from .geometric_certificates import _power_product


def _budget(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected positive integer budget")


def _lattice(lattice):
    if type(lattice) is not Lattice or not 1 <= lattice.rank <= 4:
        raise ValueError("Bounded enumeration supports lattice ranks 1 through 4")


def _coords(values,n,integer=False):
    a = tuple(islice(values,n+1))
    allowed = (int,) if integer else (int,F)
    if len(a)!=n or any(type(x) not in allowed for x in a):
        raise ValueError("Expected exact coefficient coordinates of the specified rank")
    return a if integer else tuple(map(native_fraction,a))


def distance_squared(lattice,left,right):
    """Squared Euclidean distance in the real span, in coefficient coordinates."""
    if type(lattice) is not Lattice:
        raise TypeError("Expected a Lattice")
    n = lattice.rank
    x,y = _coords(left,n),_coords(right,n)
    d = tuple(a-b for a,b in zip(x,y))
    return sum((d[i]*lattice.gram[i][j]*d[j] for i in range(n) for j in range(n)),F(0))


def _box(lattice,target,upper,max_candidates):
    _budget(max_candidates)
    dual = inverse(lattice.gram)
    intervals = []
    for i,t in enumerate(target):
        a,b = t.numerator,t.denominator
        s = upper*dual[i][i]*b*b
        radius = isqrt(s.numerator//s.denominator)
        lo = -((radius-a)//b)
        hi = (a+radius)//b
        intervals.append((lo,hi))
    count = prod(max(0,hi-lo+1) for lo,hi in intervals)
    if count > max_candidates:
        raise ValueError("Certified coordinate box exceeds candidate budget")
    return tuple(intervals),count


def _points(intervals):
    return product(*(range(a,b+1) for a,b in intervals))


def _extend(basis,x):
    """Incremental rational row echelon independence check."""
    v = list(map(native_fraction,x))
    for j,w in basis:
        a = v[j]
        if a:
            v = [c-a*d for c,d in zip(v,w)]
    j = next((i for i,c in enumerate(v) if c),None)
    if j is None:
        return False
    a = v[j]
    basis.append((j,tuple(c/a for c in v)))
    return True


def _exact_values(values,allowed):
    return type(values) is tuple and all(type(x) in allowed for x in values)


def _integer_rows(rows):
    return type(rows) is tuple and all(_exact_values(row,(int,)) for row in rows)


@dataclass(frozen=True)
class MinimaCertificate:
    lattice: Lattice
    squared_minima: tuple
    vectors: tuple
    box: tuple
    candidates: int

    def verify(self,*,max_candidates=100_000):
        """Re-enumerate the certified box; the record itself is not a proof token."""
        try:
            return (_exact_values(self.squared_minima,(int,F))
                    and _integer_rows(self.vectors) and _integer_rows(self.box)
                    and type(self.candidates) is int
                    and self == successive_minima(self.lattice,max_candidates=max_candidates))
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False


def successive_minima(lattice,*,max_candidates=100_000):
    """All squared successive Euclidean minima by bounded exact enumeration.

    The coordinate units supply an independent family within the initial
    radius. The box is guaranteed to contain every vector of that radius.
    Greedy independent selection in increasing squared norm gives the
    minima; it is not a claim that the selected vectors form a Z-basis.
    """
    _lattice(lattice)
    n = lattice.rank
    zero = (F(0),)*n
    upper = max(lattice.gram[i][i] for i in range(n))
    box,count = _box(lattice,zero,upper,max_candidates)
    eligible = []
    for x in _points(box):
        # The span of a ball is unchanged by identifying x and -x.
        if next((a for a in x if a),0)<=0:
            continue
        q = distance_squared(lattice,x,zero)
        if q<=upper:
            eligible.append((q,x))
    basis,values,vectors = [],[],[]
    for q,x in sorted(eligible):
        if _extend(basis,x):
            values.append(q)
            vectors.append(x)
            if len(basis)==n:
                break
    if len(basis)!=n:
        raise ArithmeticError("Certified search failed to span the lattice")
    return MinimaCertificate(lattice,tuple(values),tuple(vectors),box,count)


@dataclass(frozen=True)
class ClosestPointCertificate:
    lattice: Lattice
    target: tuple
    point: tuple
    distance_squared: F
    multiplicity: int
    box: tuple
    candidates: int

    @property
    def unique(self):
        return self.multiplicity==1

    def verify(self,*,max_candidates=100_000):
        try:
            return (_exact_values(self.target,(int,F)) and _exact_values(self.point,(int,))
                    and type(self.distance_squared) in (int,F)
                    and type(self.multiplicity) is int and type(self.candidates) is int
                    and _integer_rows(self.box)
                    and self == closest_point(self.lattice,self.target,max_candidates=max_candidates))
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False


def closest_point(lattice,target,*,max_candidates=100_000):
    """Exact closest lattice point to a rational target in the lattice span.

    All ties are counted; the lexicographically least minimizer is returned.
    Coordinate rounding supplies only the initial upper bound.
    """
    _lattice(lattice)
    t = _coords(target,lattice.rank)
    seed = tuple((a+F(1,2)).__floor__() for a in t)
    upper = distance_squared(lattice,t,seed)
    box,count = _box(lattice,t,upper,max_candidates)
    best,witness,multiplicity = upper,None,0
    for x in _points(box):
        q = distance_squared(lattice,t,x)
        if q<best:
            best,witness,multiplicity = q,x,1
        elif q==best:
            witness = x if witness is None else min(witness,x)
            multiplicity += 1
    if witness is None:
        raise ArithmeticError("Initial closest-point bound was not attained")
    return ClosestPointCertificate(lattice,t,witness,best,multiplicity,box,count)


def _line_bound(proof,*,max_entries,max_bits):
    if type(proof) is not PolygonProof:
        raise TypeError("Expected a replayable PolygonProof")
    p = proof.check(max_entries=max_entries,max_bits=max_bits)
    if p.lattice.rank==1:
        return p.lattice,1,1/p.lattice.det_squared
    w = next(w for w in p.bounds if w.grade==1)
    return p.lattice,w.exponent,w.bound


@dataclass(frozen=True)
class MetricBoundCertificate:
    """Replayable non-enumerative consequence of an actual polygon proof."""
    proof: PolygonProof
    point: tuple
    target: tuple | None

    def __post_init__(self):
        if type(self.proof) is not PolygonProof:
            raise TypeError("Expected a replayable PolygonProof")
        # A derived rank can be smaller than the root; bound consumption here.
        p = tuple(islice(self.point,65))
        if not p or len(p)>64 or any(type(x) is not int for x in p):
            raise ValueError("Expected native integer point coordinates")
        object.__setattr__(self,"point",p)
        if self.target is not None:
            object.__setattr__(self,"target",_coords(self.target,len(p)))

    def check(self,*,max_entries=4096,max_bits=1_000_000):
        L,m,C = _line_bound(self.proof,max_entries=max_entries,max_bits=max_bits)
        x = _coords(self.point,L.rank,True)
        if self.target is None:
            if not any(x):
                raise ValueError("Shortest vector must be nonzero")
            q = distance_squared(L,x,(0,)*L.rank)
            if _power_product(((q,m),(C,1)),max_bits)!=1:
                raise ValueError("Candidate does not attain the certified lower bound")
        else:
            t = _coords(self.target,L.rank)
            q = distance_squared(L,x,t)
            # If 2*distance < certified lower bound on lambda_1,
            # every other lattice point is strictly farther by triangle inequality.
            if q and _power_product(((4*q,m),(C,1)),max_bits)>=1:
                raise ValueError("Candidate is not inside the certified uniqueness radius")
        return q

    def verify(self,*,max_entries=4096,max_bits=1_000_000):
        try:
            self.check(max_entries=max_entries,max_bits=max_bits)
            return True
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False


def certify_shortest(proof,vector,*,max_entries=4096,max_bits=1_000_000):
    c = MetricBoundCertificate(proof,vector,None)
    c.check(max_entries=max_entries,max_bits=max_bits)
    return c


def certify_unique_closest(proof,target,point,*,max_entries=4096,max_bits=1_000_000):
    c = MetricBoundCertificate(proof,point,target)
    c.check(max_entries=max_entries,max_bits=max_bits)
    return c


def main():
    L = Lattice("oblique",((5,6),(6,8)))
    m = successive_minima(L)
    c = closest_point(L,(F(1,2),F(1,2)))
    print("squared successive minima:",m.squared_minima,"witnesses:",m.vectors)
    print("closest point:",c.point,"squared distance:",c.distance_squared,"ties:",c.multiplicity)
    assert m.verify() and c.verify()


if __name__ == "__main__":
    main()
