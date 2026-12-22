"""CXLVII: exact minimum index for a prescribed complete saturated flag.

The flag is supplied as rows of a unimodular adapted basis. This is
inverse design, not discovery of an arbitrary canonical flag.
"""
from dataclasses import dataclass
from functools import cache
from fractions import Fraction as F
from ._rational import native_fraction, native_rational
from math import isqrt, prod

from .arithmetic_agreement import arithmetic_agreement
from .arithmetic_flag_control import divisors
from .coupled_examples import FlagCertificate, certify_flag, units
from .dual_examples import determinant, inverse
from .level_geometry import LevelStructure
from .saturated_agreement import SaturatedAgreementDomain
from .transformations import Lattice, LatticeMap, matmul, transpose

MAX_RANK = 8


def _basis(lattice,basis):
    if type(lattice) is not Lattice or not 1 <= lattice.rank <= MAX_RANK:
        raise ValueError("Expected a positive-rank lattice of rank at most eight")
    n = lattice.rank
    b = tuple(tuple(row) for row in basis)
    if (len(b)!=n or any(len(row)!=n or any(type(x) is not int for x in row)
                        for row in b) or abs(determinant(b))!=1):
        raise ValueError("Expected a unimodular adapted row basis")
    return b


def _gram(lattice,basis):
    return matmul(basis,matmul(lattice.gram,transpose(basis)))


def projected_lengths(lattice,basis):
    """Squared Gram-Schmidt lengths, intrinsic to the saturated flag."""
    b = _basis(lattice,basis)
    g = _gram(lattice,b)
    prefix = (F(1),)+tuple(determinant(tuple(row[:i] for row in g[:i]))
                              for i in range(1,lattice.rank+1))
    return tuple(y/x for x,y in zip(prefix,prefix[1:]))


def optimal_diagonal(lengths):
    """Componentwise least positive integral diagonal satisfying strict order."""
    a = tuple(map(native_rational, lengths))
    if not a or any(type(x) not in (int,F) or x<=0 for x in a):
        raise ValueError("Expected positive exact squared quotient lengths")
    d = [1]
    for x,y in zip(a,a[1:]):
        q = d[-1]**2*native_fraction(x)/native_fraction(y)
        d.append(isqrt(q.numerator//q.denominator)+1)
    return tuple(d)


def _scaled(lengths,diagonal):
    return tuple(a*d*d for a,d in zip(lengths,diagonal))


def _strict(values):
    return all(a<b for a,b in zip(values,values[1:]))


def _multiplicity(diagonal):
    n = len(diagonal)
    return prod(d**(n-i-1) for i,d in enumerate(diagonal))


@dataclass(frozen=True)
class CompleteFlagControl:
    lattice: Lattice
    basis: tuple
    lengths: tuple
    diagonal: tuple
    inclusion: LatticeMap
    flag: FlagCertificate

    @property
    def index(self):
        return prod(self.diagonal)

    @property
    def minimum_count(self):
        """Actual sublattices attaining the global minimum, not isometry classes."""
        return _multiplicity(self.diagonal)

    @property
    def scaled_lengths(self):
        return _scaled(self.lengths,self.diagonal)

    def verify(self):
        try:
            if (type(self.basis) is not tuple
                    or any(type(r) is not tuple for r in self.basis)
                    or type(self.lengths) is not tuple
                    or any(type(x) not in (int,F) for x in self.lengths)
                    or type(self.diagonal) is not tuple
                    or any(type(x) is not int or x<1 for x in self.diagonal)
                    or type(self.inclusion) is not LatticeMap
                    or type(self.flag) is not FlagCertificate):
                return False
            b = _basis(self.lattice,self.basis)
            n = self.lattice.rank
            if (self.lengths != projected_lengths(self.lattice,b)
                    or len(self.diagonal)!=n or self.diagonal[0]!=1):
                return False
            s = self.scaled_lengths
            # Verify local minimality independently of the integer-sqrt constructor.
            if not _strict(s):
                return False
            for i in range(1,n):
                if (self.diagonal[i]-1)**2*self.lengths[i] > s[i-1]:
                    return False
            cols = transpose(tuple(tuple(d*x for x in r)
                                   for d,r in zip(self.diagonal,b)))
            j = self.inclusion
            if (j.target!=self.lattice or j.matrix!=cols
                    or not j.is_isometric_embedding
                    or abs(determinant(j.matrix))!=self.index
                    or j.source.det_squared!=self.index**2*self.lattice.det_squared):
                return False
            return (self.flag.gram==j.source.gram and self.flag.basis==units(n)
                    and self.flag.ranks==tuple(range(n+1)) and self.flag.canonical
                    and tuple(q.det_squared for q in self.flag.quotients)==s)
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False


def control_complete_flag(lattice,basis):
    b = _basis(lattice,basis)
    a = projected_lengths(lattice,b)
    d = optimal_diagonal(a)
    rows = tuple(tuple(k*x for x in row) for k,row in zip(d,b))
    sub = Lattice("controlled-"+lattice.name,_gram(lattice,rows))
    entry = LatticeMap(sub,lattice,transpose(rows))
    flag = certify_flag(sub.gram,units(lattice.rank),tuple(range(lattice.rank+1)))
    result = CompleteFlagControl(lattice,b,a,d,entry,flag)
    if not result.verify():
        raise ArithmeticError("Complete flag control certificate failed")
    return result


def classify_sublattice(lattice,basis,columns):
    """Return adapted column HNF, quotient lengths and canonical flag test.

    The sublattice may be supplied in any full integral basis in the
    original lattice chart. Normalization is in the prescribed flag chart.
    """
    b = _basis(lattice,basis)
    n = lattice.rank
    c = tuple(tuple(r) for r in columns)
    if (len(c)!=n or any(len(r)!=n or any(type(x) is not int for x in r)
                         for r in c)):
        raise ValueError("Expected an integral square column basis")
    adapted = Lattice("adapted-"+lattice.name,_gram(lattice,b))
    raw = matmul(inverse(transpose(b)),c)
    h = LevelStructure(adapted,tuple(tuple(int(x) for x in r) for r in raw)).kernel
    diagonal = tuple(h[i][i] for i in range(n))
    s = _scaled(projected_lengths(lattice,b),diagonal)
    # Independent projected metric certificate in the actual HNF basis.
    g = _gram(adapted,transpose(h))
    flag = certify_flag(g,units(n),tuple(range(n+1)))
    if tuple(q.det_squared for q in flag.quotients)!=s or flag.canonical!=_strict(s):
        raise ArithmeticError("HNF quotient geometry mismatch")
    return h,s,flag.canonical


def count_at_index(lattice,basis,m,*,max_states=100_000):
    """Count all realizing sublattices via ordered factorizations of m.

    Only diagonal tuples are visited, with an explicit recursion budget.
    Off-diagonal HNF choices are counted by their exact multiplicities.
    """
    a = projected_lengths(lattice,basis)
    divisors(m)  # validate the shared bounded positive index
    if type(max_states) is not int or max_states<1:
        raise ValueError("Expected positive state budget")
    n = len(a)
    visited = 0

    # Earlier factorizations with the same suffix and preceding slope
    # have identical continuation counts. Preserve each prefix's weight
    # in the caller, but charge only distinct suffix computations.
    @cache
    def visit(i,left,previous):
        nonlocal visited
        visited += 1
        if visited>max_states:
            raise ValueError("Factorization state budget exceeded")
        if i==n:
            return int(left==1)
        total = 0
        for d in ((left,) if i==n-1 else divisors(left)):
            q = a[i]*d*d
            if previous is None or q>previous:
                total += d**(n-i-1)*visit(i+1,left//d,q)
        return total

    return visit(0,m,None)


def controlled_agreement_flag(domain,basis):
    """Extend diagonal congruences to the original ambient chart.

    The CXLV rank/modulus/index budgets apply to the actual intersection.
    The minimum is over all finite-index sublattices of the kernel.
    """
    if (type(domain) is not SaturatedAgreementDomain or not domain.verify()
            or not domain.rank):
        raise ValueError("Expected a positive verified agreement domain")
    c = control_complete_flag(domain.inclusion.source,basis)
    # U gives ambient coordinates in the kernel chart on the first k rows.
    covectors = matmul(inverse(transpose(c.basis)),
                       inverse(domain.kernel.basis)[:domain.rank])
    if any(x.denominator!=1 for row in covectors for x in row):
        raise ArithmeticError("Nonintegral extended coordinate row")
    conditions = tuple((d,tuple(int(x) for x in row))
                       for d,row in zip(c.diagonal,covectors) if d>1)
    a = arithmetic_agreement(domain,conditions)
    h = LevelStructure(c.lattice,tuple(tuple(int(x) for x in row)
                                      for row in c.inclusion.matrix))
    if a.indices!=(c.index,)*3 or a.kernel.level!=h:
        raise ArithmeticError("Minimum-index agreement realization mismatch")
    return c,a


def worked_example():
    return control_complete_flag(Lattice("oblique",((4,2,0),(2,2,1),(0,1,2))),units(3))


def main():
    c = worked_example()
    assert c.verify()
    print("Projected squared lengths:",tuple(map(str,c.lengths)))
    print("Optimal diagonal:",c.diagonal,"index:",c.index)
    print("Number of minimizers:",c.minimum_count)
    assert count_at_index(c.lattice,c.basis,c.index)==c.minimum_count
    from .agreement_filtration import reversal_example
    from .symbolic_maps import prove_equal
    d = reversal_example((4,1,1,9),(0,0,0,1))
    b = tuple(d.kernel.coordinates(v) for v in units(4)[:3])
    f,a = controlled_agreement_flag(d,b)
    assert f.index==12 and a.verify()
    assert prove_equal(*d.composition.restricted_expressions(
        a.kernel_inclusion.then(d.inclusion)))


if __name__ == "__main__":
    main()
