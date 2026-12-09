"""CXLVI: inverse arithmetic control of planar canonical directions."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import gcd, isqrt

from .arithmetic_agreement import CongruenceKernel, arithmetic_agreement, congruence_kernel
from .dual_examples import inverse, rational_filtration
from .euclidean_minima import _box, _points, distance_squared
from .rational_product_formula import MAX_COMPONENT
from .saturated_agreement import SaturatedAgreementDomain
from .transformations import Lattice, matmul, transpose


def _plane(lattice):
    if type(lattice) is not Lattice or lattice.rank != 2:
        raise ValueError("Expected a rank-two Euclidean lattice")


def _primitive(direction):
    v = tuple(direction)
    if len(v)!=2 or any(type(x) is not int for x in v) or gcd(*v)!=1:
        raise ValueError("Expected a primitive integer direction")
    return v if next(x for x in v if x)>0 else tuple(-x for x in v)


def _index(m):
    if type(m) is not int or not 1<=m<=MAX_COMPONENT:
        raise ValueError("Expected positive bounded integer index")


def _norm(lattice,v):
    return distance_squared(lattice,v,(0,0))


def minimum_index(lattice,direction):
    """Minimum over all full-rank sublattices with prescribed canonical line.

    Strict threshold, including the boundary. No floating square roots.
    """
    _plane(lattice)
    a = _norm(lattice,_primitive(direction))
    q = a*a/lattice.det_squared
    return isqrt(q.numerator//q.denominator)+1


def divisors(m):
    _index(m)
    small = tuple(k for k in range(1,isqrt(m)+1) if m%k==0)
    return small+tuple(m//k for k in reversed(small) if k*k!=m)


def direction_count(lattice,direction,m):
    """Count all index-m sublattices with this rational first stage.

    The primitive generator in the sublattice may be k times the ambient
    primitive generator. There are exactly k HNF choices for each k|m.
    """
    _plane(lattice)
    a = _norm(lattice,_primitive(direction))
    return sum(k for k in divisors(m) if k**4*a*a < m*m*lattice.det_squared)


@dataclass(frozen=True)
class DirectionControl:
    lattice: Lattice
    direction: tuple
    index: int
    congruence: CongruenceKernel

    def verify(self):
        try:
            if (type(self.direction) is not tuple
                    or self.direction != _primitive(self.direction)
                    or type(self.index) is not int
                    or type(self.congruence) is not CongruenceKernel
                    or not self.congruence.verify()
                    or self.congruence.level.lattice != self.lattice
                    or self.index != minimum_index(self.lattice,self.direction)
                    or self.index != self.congruence.index):
                return False
            a,b = self.direction
            expected = () if self.index==1 else (
                (self.index,((-b)%self.index,a%self.index)),)
            if self.congruence.conditions != expected:
                return False
            level = self.congruence.level
            if level.label(self.direction)!=(0,0):
                return False
            flag = rational_filtration(level.kernel_lattice().gram)
            if tuple(s.rank for s in flag)!=(0,1,2):
                return False
            x,y = matmul(level.kernel,transpose(flag[1].basis))
            return x[0]*b==y[0]*a and gcd(int(x[0]),int(y[0]))==1
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError):
            return False


def control_direction(lattice,direction):
    v = _primitive(direction)
    m = minimum_index(lattice,v)
    _index(m)
    a,b = v
    c = congruence_kernel(lattice,() if m==1 else ((m,(-b,a)),))
    result = DirectionControl(lattice,v,m,c)
    if not result.verify():
        raise ArithmeticError("Minimum-index control failed")
    return result


def controlled_agreement(domain,direction):
    """Extend the chosen primitive covector through the full kernel chart.

    The ambient extension is integral because the CXLII chart is
    unimodular. It preserves the exact original guarded transformation.
    """
    if (type(domain) is not SaturatedAgreementDomain or not domain.verify()
            or domain.rank!=2):
        raise ValueError("Expected a verified rank-two agreement domain")
    c = control_direction(domain.inclusion.source,direction)
    a,b = c.direction
    row = matmul(((-b,a),),inverse(domain.kernel.basis)[:2])[0]
    if any(x.denominator!=1 for x in row):
        raise ArithmeticError("Kernel coordinate extension failed")
    result = arithmetic_agreement(domain,() if c.index==1 else
                                  ((c.index,tuple(int(x) for x in row)),))
    if (result.indices!=(c.index,)*3
            or result.kernel.level!=c.congruence.level):
        raise ArithmeticError("Ambient arithmetic control failed")
    return c,result


def index_distribution(lattice,m,*,max_candidates=100_000):
    """Exact finite count of all split neighbors, by unoriented direction.

    Enumerate primitive lines with squared norm strictly below m sqrt(D).
    The integer upper radius is only a box bound; the strict test is exact.
    The returned semistable count is sigma_1(m) minus the disjoint counts.
    """
    _plane(lattice)
    ds = divisors(m)
    bound = m*m*lattice.det_squared
    upper = F(isqrt(bound.numerator//bound.denominator)+1)
    box,_ = _box(lattice,(F(0),F(0)),upper,max_candidates)
    rows = []
    for v in _points(box):
        if gcd(*v)!=1 or next(x for x in v if x)<0:
            continue
        if _norm(lattice,v)**2 < bound:
            count = direction_count(lattice,v,m)
            if count:
                rows.append((v,count))
    rows = tuple(sorted(rows))
    semistable = sum(ds)-sum(c for _,c in rows)
    if semistable<0:
        raise ArithmeticError("Overlapping canonical directions")
    return rows,semistable


def main():
    from .agreement_minima import tilted_example
    from .symbolic_maps import prove_equal
    square = Lattice("square",((1,0),(0,1)))
    c = control_direction(square,(1,1))
    print("Minimum diagonal index:",c.index)
    print("Index-two distribution:",index_distribution(square,2))
    print("Index-three distribution:",index_distribution(square,3))
    d = tilted_example().domain
    c,a = controlled_agreement(d,(1,1))
    print("Controlled agreement index:",c.index)
    entry = a.kernel_inclusion.then(d.inclusion)
    assert c.verify() and a.verify()
    assert prove_equal(*d.composition.restricted_expressions(entry))


if __name__ == "__main__":
    main()
