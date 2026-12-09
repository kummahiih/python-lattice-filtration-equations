"""CLI: exact minimum-index control for general prescribed saturated flags.

Uses the CXLIX block recurrence and CL complete bounded stability
decision. The existing rank-one/two entry points retain their scope.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import lcm, prod

from .arithmetic_agreement import arithmetic_agreement
from .arithmetic_flag_control import divisors
from .block_flag_control import (
    _data, _ordered, _Search, _greedy, _count, _block_matrix, _multiplicity,
)
from .complete_flag_control import _gram
from .coupled_examples import QuotientCertificate, units
from .dual_examples import determinant, inverse
from .level_geometry import LevelStructure
from .saturated_agreement import SaturatedAgreementDomain
from .stability_certificates import decide_stability
from .transformations import Lattice, LatticeMap, matmul, transpose


def _positive_budget(value):
    if type(value) is not int or value<1:
        raise ValueError("Expected positive integer budget")


def _diagonals(n,m):
    if n==1:
        yield (m,)
    else:
        for q in divisors(m):
            for tail in _diagonals(n-1,m//q):
                yield (q,)+tail


def _hnfs(n,m):
    """Stream each upper triangular column HNF exactly once.

    Avoid itertools.product's materialization of potentially large
    ranges: the mutable local buffer is frozen only at the leaf.
    """
    positions = tuple((i,j) for i in range(n) for j in range(i+1,n))
    for diag in _diagonals(n,m):
        h = [[diag[i] if i==j else 0 for j in range(n)] for i in range(n)]

        def fill(t):
            if t==len(positions):
                yield tuple(tuple(row) for row in h)
            else:
                i,j = positions[t]
                for x in range(diag[i]):
                    h[i][j] = x
                    yield from fill(t+1)

        yield from fill(0)


class _GeneralSearch(_Search):
    def __init__(self,max_candidates,max_entries):
        super().__init__(max_candidates)
        _positive_budget(max_entries)
        self.max_entries = max_entries

    def options(self,block,q):
        if block.rank<=2:
            return super().options(block,q)
        key = block,q
        if key not in self.cache:
            self.tick()
            count,first = 0,None
            for h in _hnfs(block.rank,q):
                self.tick()
                g = _gram(block,transpose(h))
                sub = Lattice("candidate",g)
                # A budget exception is propagated, never counted as
                # instability. Reserve all CL coordinate-box candidates.
                decision = decide_stability(sub,max_candidates=self.remaining,
                                            max_entries=self.max_entries)
                self.tick(decision.candidates)
                if decision.semistable:
                    count += 1
                    if first is None:
                        first = h
            self.cache[key] = count,first
        return self.cache[key]


def _geometry(lattice,basis,ranks,search):
    b,r,blocks = _data(lattice,basis,ranks,general=True)
    if any(not _ordered(a,1,c,1) for a,c in zip(blocks,blocks[1:])):
        raise ValueError("Projected quotient slopes are not strictly increasing")
    quotients = []
    for block in blocks:
        if search.options(block,1)[0]!=1:
            raise ValueError("Projected quotient is unstable")
        quotients.append(QuotientCertificate(block.rank,block.gram,
                                              block.det_squared,True))
    g = _gram(lattice,b)
    cumulative = tuple(determinant(tuple(row[:k] for row in g[:k])) for k in r)
    if any(q.det_squared!=y/x for q,x,y in zip(quotients,cumulative,cumulative[1:])):
        raise ArithmeticError("Projected determinant ledger mismatch")
    return GeneralFlagGeometry(lattice,b,r,tuple(quotients),cumulative)


@dataclass(frozen=True)
class GeneralFlagGeometry:
    """Certificate of an actual supplied flag, not a discovery algorithm."""
    lattice: Lattice
    basis: tuple
    ranks: tuple
    quotients: tuple
    cumulative_det_squared: tuple

    def verify(self,*,max_candidates=100_000,max_entries=4096):
        try:
            if (type(self.basis) is not tuple
                    or any(type(row) is not tuple or any(type(x) is not int for x in row)
                           for row in self.basis)
                    or type(self.ranks) is not tuple
                    or any(type(x) is not int for x in self.ranks)
                    or type(self.cumulative_det_squared) is not tuple
                    or any(type(x) not in (int,F) for x in self.cumulative_det_squared)
                    or type(self.quotients) is not tuple):
                return False
            for q in self.quotients:
                if (type(q) is not QuotientCertificate or type(q.rank) is not int
                        or type(q.gram) is not tuple
                        or any(type(row) is not tuple or
                               any(type(x) not in (int,F) for x in row) for row in q.gram)
                        or type(q.det_squared) not in (int,F)
                        or q.semistable is not True):
                    return False
            return self==_geometry(self.lattice,self.basis,self.ranks,
                                    _GeneralSearch(max_candidates,max_entries))
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False


def certify_general_flag(lattice,basis,ranks,*,max_candidates=100_000,max_entries=4096):
    return _geometry(lattice,basis,ranks,_GeneralSearch(max_candidates,max_entries))


@dataclass(frozen=True)
class GeneralFlagControl:
    lattice: Lattice
    basis: tuple
    ranks: tuple
    block_indices: tuple
    block_counts: tuple
    block_hnfs: tuple
    inclusion: LatticeMap
    flag: GeneralFlagGeometry

    @property
    def index(self):
        return prod(self.block_indices)

    @property
    def minimum_count(self):
        return _multiplicity(self.block_indices,self.block_counts,self.ranks)

    def verify(self,*,max_candidates=100_000,max_entries=4096):
        try:
            if (type(self.basis) is not tuple
                    or any(type(row) is not tuple or any(type(x) is not int for x in row)
                           for row in self.basis)
                    or any(type(v) is not tuple or any(type(x) is not int for x in v)
                           for v in (self.ranks,self.block_indices,self.block_counts))
                    or type(self.block_hnfs) is not tuple
                    or any(type(h) is not tuple or any(type(row) is not tuple
                           or any(type(x) is not int for x in row) for row in h)
                           for h in self.block_hnfs)
                    or type(self.inclusion) is not LatticeMap
                    or type(self.flag) is not GeneralFlagGeometry):
                return False
            b,r,blocks = _data(self.lattice,self.basis,self.ranks,general=True)
            search = _GeneralSearch(max_candidates,max_entries)
            expected = _greedy(blocks,self.index,max_candidates,search=search)
            if (self.block_indices,self.block_counts,self.block_hnfs)!=expected:
                return False
            cols = matmul(transpose(b),_block_matrix(self.block_hnfs,r))
            j = self.inclusion
            if (j.target!=self.lattice or j.matrix!=cols
                    or not j.is_isometric_embedding
                    or abs(determinant(cols))!=self.index
                    or j.source.det_squared!=self.index**2*self.lattice.det_squared
                    or self.flag.lattice!=j.source
                    or self.flag.basis!=units(j.source.rank) or self.flag.ranks!=r):
                return False
            return (self.flag.verify(max_candidates=max_candidates,max_entries=max_entries)
                    and tuple(x.det_squared for x in self.flag.quotients)==tuple(
                        q*q*block.det_squared for q,block in zip(self.block_indices,blocks)))
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False

    def dual_certificate(self,*,max_candidates=100_000,max_entries=4096):
        """Reversed annihilator flag on an index-preserving superlattice."""
        if not self.verify(max_candidates=max_candidates,max_entries=max_entries):
            raise ValueError("Invalid general flag control")
        j = self.inclusion.dual()
        n = self.lattice.rank
        flag = certify_general_flag(j.target,tuple(reversed(units(n))),
                    tuple(n-r for r in reversed(self.ranks)),
                    max_candidates=max_candidates,max_entries=max_entries)
        if (not j.is_isometric_embedding or abs(determinant(j.matrix))!=self.index
                or tuple(q.det_squared for q in flag.quotients)!=tuple(
                    1/q.det_squared for q in reversed(self.flag.quotients))):
            raise ArithmeticError("Dual quotient ledger mismatch")
        return j,flag


def control_general_flag(lattice,basis,ranks,*,max_index=128,
                         max_candidates=100_000,max_entries=4096):
    """Global minimum if successful, for arbitrary block widths, rank <= 8.

    Candidate budgets apply separately to search and final flag replay.
    Compound entries are bounded per metric by the CL decision API.
    """
    b,r,blocks = _data(lattice,basis,ranks,general=True)
    search = _GeneralSearch(max_candidates,max_entries)
    indices,counts,hnfs = _greedy(blocks,max_index,max_candidates,search=search)
    cols = matmul(transpose(b),_block_matrix(hnfs,r))
    sub = Lattice("general-controlled-"+lattice.name,_gram(lattice,transpose(cols)))
    entry = LatticeMap(sub,lattice,cols)
    flag = certify_general_flag(sub,units(lattice.rank),r,
                    max_candidates=max_candidates,max_entries=max_entries)
    c = GeneralFlagControl(lattice,b,r,indices,counts,hnfs,entry,flag)
    if not c.verify(max_candidates=max_candidates,max_entries=max_entries):
        raise ArithmeticError("General flag control verification failed")
    return c


def general_count_at_index(lattice,basis,ranks,m,*,max_candidates=100_000,max_entries=4096):
    _,r,blocks = _data(lattice,basis,ranks,general=True)
    return _count(blocks,r,m,_GeneralSearch(max_candidates,max_entries))


def controlled_general_agreement(domain,basis,ranks,*,max_index=128,
                                 max_candidates=100_000,max_entries=4096):
    if (type(domain) is not SaturatedAgreementDomain or not domain.verify()
            or not domain.rank):
        raise ValueError("Expected verified positive agreement domain")
    c = control_general_flag(domain.inclusion.source,basis,ranks,max_index=max_index,
                             max_candidates=max_candidates,max_entries=max_entries)
    rows = matmul(inverse(c.inclusion.matrix),inverse(domain.kernel.basis)[:domain.rank])
    conditions = []
    for row in rows:
        m = lcm(*(x.denominator for x in row))
        if m>1:
            conditions.append((m,tuple(int(m*x) for x in row)))
    a = arithmetic_agreement(domain,conditions)
    expected = LevelStructure(c.lattice,tuple(tuple(int(x) for x in row)
                                              for row in c.inclusion.matrix))
    if a.indices!=(c.index,)*3 or a.kernel.level!=expected:
        raise ArithmeticError("General flag agreement mismatch")
    return c,a


def worked_example():
    g = ((1,0,0,0),(0,1,0,0),(0,0,2,0),(0,0,0,1))
    return control_general_flag(Lattice("rank-three-block",g),units(4),(0,3,4))


def main():
    c = worked_example()
    assert c.verify()
    print("Block indices:",c.block_indices,"index:",c.index)
    print("Minimum count:",c.minimum_count)
    assert general_count_at_index(c.lattice,c.basis,c.ranks,c.index)==c.minimum_count
    j,f = c.dual_certificate()
    assert f.verify() and j.is_isometric_embedding
    from .agreement_filtration import reversal_example
    from .symbolic_maps import prove_equal
    d = reversal_example((1,1,2,1,9),(0,0,0,0,1))
    b = tuple(d.kernel.coordinates(v) for v in units(5)[:4])
    a,r = controlled_general_agreement(d,b,(0,3,4))
    assert a.index==4 and r.verify()
    assert prove_equal(*d.composition.restricted_expressions(
        r.kernel_inclusion.then(d.inclusion)))


if __name__=="__main__":
    main()
