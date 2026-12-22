"""CXLVIII: exact inverse design for prescribed rank-three (1,2) flags.

The rank-two projected quotient must be semistable, not just large.
Bounded enumeration of planar HNFs supplies the missing shape test.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_rational
from math import isqrt, lcm

from .arithmetic_agreement import arithmetic_agreement
from .arithmetic_flag_control import divisors
from .advanced_examples import projected_gram
from .complete_flag_control import _basis, _gram
from .coupled_examples import FlagCertificate, certify_flag, units
from .dual_examples import determinant, inverse, rational_filtration
from .level_geometry import LevelStructure
from .rational_product_formula import MAX_COMPONENT
from .saturated_agreement import SaturatedAgreementDomain
from .transformations import Lattice, LatticeMap, matmul, transpose


def _data(lattice,basis):
    b = _basis(lattice,basis)
    if lattice.rank != 3:
        raise ValueError("Expected rank three")
    g = _gram(lattice,b)
    return b,g[0][0],Lattice("projected-plane",projected_gram(g,1))


def _budget(n):
    if type(n) is not int or n<1:
        raise ValueError("Expected positive integer budget")


def _plane_hnfs(plane,m,remaining):
    """Count semistable sublattices; return first witness and work used."""
    if type(plane) is not Lattice or plane.rank!=2:
        raise ValueError("Expected a plane")
    count,first,work = 0,None,0
    for d in divisors(m):
        for e in range(d):
            work += 1
            if work>remaining:
                raise ValueError("Planar HNF candidate budget exceeded")
            h = ((d,e),(0,m//d))
            g = _gram(plane,transpose(h))
            if len(rational_filtration(g))==2:
                count += 1
                if first is None:
                    first = h
    return count,first,work


def semistable_count(plane,m,*,max_candidates=100_000):
    _budget(max_candidates)
    return _plane_hnfs(plane,m,max_candidates)[0]


def volume_lower_bound(a,D):
    """Least q with a^2 < q^2 D (strict slope inequality for k=1)."""
    a, D = map(native_rational, (a, D))
    if any(type(x) not in (int,F) or x<=0 for x in (a,D)):
        raise ValueError("Expected positive exact squared quantities")
    r = F(a)**2/F(D)
    return isqrt(r.numerator//r.denominator)+1


def partial_count_at_index(lattice,basis,m,*,max_candidates=100_000):
    """All actual index-m sublattices realizing precisely the (1,2) flag."""
    _,a,plane = _data(lattice,basis)
    _budget(max_candidates)
    total,remaining = 0,max_candidates
    for k in divisors(m):
        q = m//k
        if k**4*a*a < q*q*plane.det_squared:
            count,_,work = _plane_hnfs(plane,q,remaining)
            remaining -= work
            total += k*k*count
    return total


def _search(a,plane,max_index,max_candidates):
    if type(max_index) is not int or not 1<=max_index<=MAX_COMPONENT:
        raise ValueError("Expected bounded positive index cap")
    _budget(max_candidates)
    lower = volume_lower_bound(a,plane.det_squared)
    remaining = max_candidates
    for q in range(lower,max_index+1):
        count,h,work = _plane_hnfs(plane,q,remaining)
        remaining -= work
        if count:
            return q,count,h
    raise ValueError("No feasible partial flag within index cap")


@dataclass(frozen=True)
class PartialFlagControl:
    lattice: Lattice
    basis: tuple
    lower_bound: int
    index: int
    minimum_count: int
    quotient_hnf: tuple
    inclusion: LatticeMap
    flag: FlagCertificate

    def verify(self,*,max_candidates=100_000):
        try:
            if (type(self.basis) is not tuple
                    or any(type(r) is not tuple for r in self.basis)
                    or any(type(x) is not int for x in
                           (self.lower_bound,self.index,self.minimum_count))
                    or type(self.quotient_hnf) is not tuple
                    or any(type(r) is not tuple or any(type(x) is not int for x in r)
                           for r in self.quotient_hnf)
                    or type(self.inclusion) is not LatticeMap
                    or type(self.flag) is not FlagCertificate):
                return False
            b,a,plane = _data(self.lattice,self.basis)
            if self.lower_bound!=volume_lower_bound(a,plane.det_squared):
                return False
            if (self.index,self.minimum_count,self.quotient_hnf)!=_search(
                    a,plane,self.index,max_candidates):
                return False
            h = self.quotient_hnf
            cols = matmul(transpose(b),((1,0,0),(0,*h[0]),(0,*h[1])))
            j = self.inclusion
            return (j.target==self.lattice and j.matrix==cols
                    and j.is_isometric_embedding
                    and abs(determinant(cols))==self.index
                    and j.source.det_squared==self.index**2*self.lattice.det_squared
                    and self.flag.gram==j.source.gram and self.flag.basis==units(3)
                    and self.flag.ranks==(0,1,3) and self.flag.canonical
                    and self.flag.quotients[0].det_squared==a
                    and self.flag.quotients[1].det_squared==
                        self.index**2*plane.det_squared)
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False


def control_partial_flag(lattice,basis,*,max_index=128,max_candidates=100_000):
    """Exact global minimum if found; budget exhaustion is not infeasibility."""
    b,a,plane = _data(lattice,basis)
    q,count,h = _search(a,plane,max_index,max_candidates)
    cols = matmul(transpose(b),((1,0,0),(0,*h[0]),(0,*h[1])))
    gram = _gram(lattice,transpose(cols))
    sub = Lattice("partial-"+lattice.name,gram)
    entry = LatticeMap(sub,lattice,cols)
    flag = certify_flag(gram,units(3),(0,1,3))
    c = PartialFlagControl(lattice,b,volume_lower_bound(a,plane.det_squared),
                           q,count,h,entry,flag)
    if not c.verify(max_candidates=max_candidates):
        raise ArithmeticError("Partial flag certificate failed")
    return c


def controlled_partial_agreement(domain,basis,*,max_index=128,max_candidates=100_000):
    """Extend the minimizing sublattice's rational coordinate tests to L."""
    if (type(domain) is not SaturatedAgreementDomain or not domain.verify()
            or domain.rank!=3):
        raise ValueError("Expected verified rank-three agreement domain")
    c = control_partial_flag(domain.inclusion.source,basis,max_index=max_index,
                             max_candidates=max_candidates)
    rows = matmul(inverse(c.inclusion.matrix),inverse(domain.kernel.basis)[:3])
    conditions = []
    for row in rows:
        m = lcm(*(x.denominator for x in row))
        if m>1:
            conditions.append((m,tuple(int(m*x) for x in row)))
    a = arithmetic_agreement(domain,conditions)
    expected = LevelStructure(c.lattice,tuple(tuple(int(x) for x in row)
                                               for row in c.inclusion.matrix))
    if a.indices!=(c.index,)*3 or a.kernel.level!=expected:
        raise ArithmeticError("Partial agreement realization mismatch")
    return c,a


def worked_example():
    return control_partial_flag(Lattice("oblique",((4,2,0),(2,2,0),(0,0,4))),
                                units(3))


def main():
    c = worked_example()
    assert c.verify()
    print("Volume lower bound:",c.lower_bound,"exact minimum:",c.index)
    print("Minimizers:",c.minimum_count,"quotient HNF:",c.quotient_hnf)
    from .agreement_filtration import reversal_example
    from .symbolic_maps import prove_equal
    d = reversal_example((4,1,4,9),(0,0,0,1))
    b = tuple(d.kernel.coordinates(v) for v in units(4)[:3])
    f,a = controlled_partial_agreement(d,b)
    assert f.index==4 and a.verify()
    assert prove_equal(*d.composition.restricted_expressions(
        a.kernel_inclusion.then(d.inclusion)))


if __name__ == "__main__":
    main()
