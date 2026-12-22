"""CL: sufficient root-lattice bounds and complete budgeted stability tests.

Exact rational Grams, native integer exterior coordinates, no approximate
norm or implicit assumption that an exterior vector is decomposable.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import combinations, islice, product
from math import gcd, isqrt, lcm, prod

from .dual_examples import determinant, inverse
from .exterior_geometry import ExteriorPower
from .geometric_certificates import form_order
from .saturated_agreement import IntegralKernel, integral_kernel
from .transformations import Lattice, LatticeMap, matmul, transpose

MAX_RANK = 8


def _lattice(lattice):
    if type(lattice) is not Lattice or not 1<=lattice.rank<=MAX_RANK:
        raise ValueError("Expected positive lattice rank at most eight")


def _budget(value):
    if type(value) is not int or value<1:
        raise ValueError("Expected positive integer budget")


def _exact(value):
    if type(value) not in (int,F):
        raise ValueError("Expected exact rational")
    return native_fraction(value)


def root_gram(n):
    if type(n) is not int or not 1<=n<=MAX_RANK:
        raise ValueError("Expected rank from one through eight")
    return tuple(tuple(1+int(i==j) for j in range(n)) for i in range(n))


def _scale(g,c):
    return tuple(tuple(c*x for x in row) for row in g)


@dataclass(frozen=True)
class RootStability:
    lattice: Lattice
    lower: F

    def verify(self):
        try:
            _lattice(self.lattice)
            c = _exact(self.lower)
            n = self.lattice.rank
            return (c>0 and form_order(_scale(root_gram(n),c),self.lattice.gram)
                    and all(c**(k*n)*(k+1)**n>self.lattice.det_squared**k
                            for k in range(1,n)))
        except (ValueError,TypeError,AttributeError,ArithmeticError):
            return False


def certify_root_stability(lattice,lower):
    c = RootStability(lattice,_exact(lower))
    if not c.verify():
        raise ValueError("Sufficient root certificate not established")
    return c


def _ldl(g):
    """Exact unit lower triangular LDL transpose factorization."""
    n = len(g)
    L = [[F(int(i==j)) for j in range(n)] for i in range(n)]
    d = []
    for i in range(n):
        pivot = F(g[i][i])-sum(L[i][k]**2*d[k] for k in range(i))
        if pivot<=0:
            raise ValueError("Nonpositive LDL pivot")
        d.append(pivot)
        for j in range(i+1,n):
            L[j][i] = (g[j][i]-sum(L[j][k]*L[i][k]*d[k] for k in range(i)))/pivot
    return tuple(map(tuple,L)),tuple(d)


def _diag(values):
    return tuple(tuple(x if i==j else 0 for j in range(len(values)))
                 for i,x in enumerate(values))


def _epsilon(n):
    e = F(1,2)
    while any(((1+e)/(1-e))**(2*k*n)*(n+1)**k >= (k+1)**n
              for k in range(1,n)):
        e /= 2
    return e


@dataclass(frozen=True)
class StableRestriction:
    inclusion: LatticeMap
    certificate: RootStability

    @property
    def index(self):
        return abs(determinant(self.inclusion.matrix))

    def verify(self):
        try:
            j = self.inclusion
            return (type(j) is LatticeMap and type(self.certificate) is RootStability
                    and j.source==self.certificate.lattice
                    and j.source.rank==j.target.rank and j.is_isometric_embedding
                    and self.index>=1
                    and j.source.det_squared==self.index**2*j.target.det_squared
                    and self.certificate.verify())
        except (ValueError,TypeError,AttributeError,ArithmeticError):
            return False


def stable_restriction(lattice,*,max_precision=32):
    """Approximate a root metric by exact dyadic square roots in LDL charts.

    Clear all rational denominators; independently certify the integral
    inclusion and root-form bound. Not a minimum-index construction.
    """
    _lattice(lattice)
    _budget(max_precision)
    n = lattice.rank
    target = root_gram(n)
    e = _epsilon(n)
    L,d = _ldl(lattice.gram)
    U,t = _ldl(target)
    left = inverse(transpose(L))
    for bits in range(1,max_precision+1):
        m = 1<<bits
        ratios = tuple(F(isqrt((x*m*m/y).numerator//(x*m*m/y).denominator),m)
                       for x,y in zip(t,d))
        if not all(ratios):
            continue
        C = matmul(left,matmul(_diag(ratios),transpose(U)))
        scale = lcm(*(x.denominator for row in C for x in row))
        h = tuple(tuple(int(x*scale) for x in row) for row in C)
        gram = matmul(transpose(h),matmul(lattice.gram,h))
        sub = Lattice("stable-"+lattice.name,gram)
        c = RootStability(sub,scale**2*(1-e)**2)
        if c.verify():
            result = StableRestriction(LatticeMap(sub,lattice,h),c)
            if not result.verify():
                raise ArithmeticError("Stable restriction verification failed")
            return result
    raise ValueError("Stability construction exceeded precision budget")


def _integer_root(x,k):
    """Floor nonnegative integer k-th root, using exact comparisons."""
    lo,hi = 0,1<<((x.bit_length()+k-1)//k)
    while lo<hi:
        mid = (lo+hi+1)//2
        if mid**k<=x:
            lo = mid
        else:
            hi = mid-1
    return lo


def primitive_exterior_kernel(lattice,k,coordinates):
    """Return a saturated rank-k chart, or None for a nondecomposable wedge.

    The coordinates must be primitive native integers in lexicographic
    exterior order. The coefficient kernel of v -> v wedge w is exact.
    """
    _lattice(lattice)
    n = lattice.rank
    if type(k) is not int or not 1<=k<n:
        raise ValueError("Expected proper positive grade")
    supports = tuple(combinations(range(n),k))
    # Read at most one excess coordinate. A malformed or unbounded
    # iterable must not bypass the rank bound by forcing materialization.
    w = tuple(islice(coordinates,len(supports)+1))
    if (len(w)!=len(supports) or any(type(x) is not int for x in w)
            or gcd(*w)!=1):
        raise ValueError("Expected primitive integral exterior coordinates")
    values = dict(zip(supports,w))
    rows = []
    for s in combinations(range(n),k+1):
        row = [0]*n
        for i,j in enumerate(s):
            row[j] = (-1)**i*values[s[:i]+s[i+1:]]
        rows.append(tuple(row))
    kernel = integral_kernel(rows,n)
    if kernel.rank!=k:
        return None
    if not kernel.verify():
        raise ArithmeticError("Invalid exterior kernel chart")
    p = ExteriorPower(lattice,k)
    actual = p.wedge(transpose(kernel.columns))
    v = tuple(actual.get(s,0) for s in supports)
    if v!=w and v!=tuple(-x for x in w):
        raise ArithmeticError("Primitive wedge recovery failed")
    return kernel


@dataclass(frozen=True)
class StabilityWitness:
    grade: int
    coordinates: tuple
    kernel: IntegralKernel
    det_squared: F

    def verify(self,lattice):
        try:
            if (type(self.grade) is not int or type(self.coordinates) is not tuple
                    or any(type(x) is not int for x in self.coordinates)
                    or type(self.kernel) is not IntegralKernel
                    or type(self.det_squared) not in (int,F)):
                return False
            if self.kernel!=primitive_exterior_kernel(lattice,self.grade,self.coordinates):
                return False
            return (ExteriorPower(lattice,self.grade).volume_squared(
                        transpose(self.kernel.columns))==self.det_squared
                    and self.det_squared**lattice.rank<=lattice.det_squared**self.grade)
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError):
            return False


@dataclass(frozen=True)
class StabilityDecision:
    lattice: Lattice
    status: str
    witness: StabilityWitness | None
    boxes: tuple
    candidates: int

    @property
    def semistable(self):
        return self.status in ("strictly_stable","semistable")

    def verify(self,*,max_candidates=100_000,max_entries=4096):
        try:
            return (type(self.status) is str and type(self.candidates) is int
                    and type(self.boxes) is tuple
                    and all(type(b) is tuple and all(type(x) is int for x in b)
                            for b in self.boxes)
                    and (self.witness is None or
                         (type(self.witness) is StabilityWitness
                          and self.witness.verify(self.lattice)))
                    and self==decide_stability(self.lattice,max_candidates=max_candidates,
                                              max_entries=max_entries))
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError):
            return False


def decide_stability(lattice,*,max_candidates=100_000,max_entries=4096):
    """Complete finite decision whenever budgets suffice; include ties.

    Count full reserved boxes, even if a strict witness ends enumeration
    early. A budget exception is not a classification of the lattice.
    """
    _lattice(lattice)
    _budget(max_candidates)
    _budget(max_entries)
    n,D = lattice.rank,lattice.det_squared
    dual = lattice.dual()
    boxes,count,tie = [],0,None
    for k in range(1,n):
        p = ExteriorPower(lattice,k)
        if p.rank**2>max_entries:
            raise ValueError("Compound metric exceeds entry budget")
        s = tuple(p.supports(max_coordinates=max_entries))
        dual_p = ExteriorPower(dual,k)
        bounds = []
        for i in s:
            a = D**k*dual_p.gram_entry(i,i)**n
            bounds.append(_integer_root(a.numerator//a.denominator,2*n))
        bounds = tuple(bounds)
        count += prod(2*r+1 for r in bounds)
        if count>max_candidates:
            raise ValueError("Exterior coordinate boxes exceed candidate budget")
        boxes.append(bounds)
        g = tuple(tuple(p.gram_entry(i,j) for j in s) for i in s)
        scale = lcm(*(x.denominator for row in g for x in row))
        integral = tuple(tuple(int(x*scale) for x in row) for row in g)
        rhs = D.numerator**k*scale**n
        for w in product(*(range(-r,r+1) for r in bounds)):
            if next((x for x in w if x),0)<=0 or gcd(*w)!=1:
                continue
            nz = tuple((i,x) for i,x in enumerate(w) if x)
            q = sum(x*y*integral[i][j] for i,x in nz for j,y in nz)
            lhs = q**n*D.denominator**k
            if lhs>rhs:
                continue
            kernel = primitive_exterior_kernel(lattice,k,w)
            if kernel is None:
                continue
            v = StabilityWitness(k,w,kernel,F(q,scale))
            if not v.verify(lattice):
                raise ArithmeticError("Exterior volume witness mismatch")
            if lhs<rhs:
                return StabilityDecision(lattice,"unstable",v,tuple(boxes),count)
            if tie is None:
                tie = v
    return StabilityDecision(lattice,"semistable" if tie else "strictly_stable",
                             tie,tuple(boxes),count)


def middle_rank_example():
    return Lattice("two-A2",((2,1,0,0),(1,2,0,0),
                            (0,0,F(5,2),F(5,4)),(0,0,F(5,4),F(5,2))))


def main():
    stable = stable_restriction(Lattice("oblique",((4,2,0),(2,2,1),(0,1,2))))
    assert stable.verify()
    print("Constructive stable index:",stable.index)
    for l in (Lattice("A4",root_gram(4)),
              Lattice("Z3",_diag((1,1,1))),middle_rank_example()):
        c = decide_stability(l)
        assert c.verify()
        print(l.name,c.status,"witness grade:",c.witness.grade if c.witness else None)


if __name__=="__main__":
    main()
