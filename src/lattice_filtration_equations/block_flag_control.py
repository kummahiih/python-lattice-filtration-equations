"""CXLIX: globally optimal arithmetic control of rank-one/two block flags."""
from dataclasses import dataclass
from functools import cache
from math import lcm, prod

from .advanced_examples import projected_gram
from .arithmetic_agreement import arithmetic_agreement
from .arithmetic_flag_control import divisors
from .complete_flag_control import _basis, _gram
from .coupled_examples import FlagCertificate, certify_flag, reverse_dual_flag, units
from .dual_examples import determinant, inverse
from .level_geometry import LevelStructure
from .partial_flag_control import _plane_hnfs, _budget
from .rational_product_formula import MAX_COMPONENT
from .saturated_agreement import SaturatedAgreementDomain
from .transformations import Lattice, LatticeMap, matmul, transpose


def _data(lattice,basis,ranks,*,general=False):
    b = _basis(lattice,basis)
    ranks = tuple(ranks)
    if (len(ranks)<2 or any(type(r) is not int for r in ranks)
            or ranks[0]!=0 or ranks[-1]!=lattice.rank
            or any(t<=s or (not general and t-s>2)
                   for s,t in zip(ranks,ranks[1:]))):
        raise ValueError("Expected increasing flag ranks with supported block widths")
    g = _gram(lattice,b)
    blocks = []
    for i,(s,t) in enumerate(zip(ranks,ranks[1:])):
        p = projected_gram(g,s)
        w = t-s
        blocks.append(Lattice(f"quotient-{i}",tuple(row[:w] for row in p[:w])))
    return b,ranks,tuple(blocks)


def _ordered(a,p,b,q):
    """Compare normalized squared covolumes without roots."""
    return (p*p*a.det_squared)**b.rank < (q*q*b.det_squared)**a.rank


class _Search:
    def __init__(self,budget):
        _budget(budget)
        self.remaining = budget
        self.cache = {}

    def tick(self,n=1):
        self.remaining -= n
        if self.remaining<0:
            raise ValueError("Block search candidate budget exceeded")

    def options(self,block,q):
        key = block,q
        if key not in self.cache:
            self.tick()
            if block.rank==1:
                result = 1,((q,),)
            else:
                count,h,work = _plane_hnfs(block,q,self.remaining)
                self.tick(work)
                result = count,h
            self.cache[key] = result
        return self.cache[key]


def _limit(max_index):
    if type(max_index) is not int or not 1<=max_index<=MAX_COMPONENT:
        raise ValueError("Expected bounded positive index cap")


def _first_threshold(previous,p,block,cap):
    """Least positive index satisfying the strict slope comparison."""
    if not _ordered(previous,p,block,cap):
        raise ValueError("No feasible block flag within index cap")
    lo,hi = 1,cap
    while lo<hi:
        mid = (lo+hi)//2
        if _ordered(previous,p,block,mid):
            hi = mid
        else:
            lo = mid+1
    return lo


def _greedy(blocks,max_index,max_candidates,*,search=None):
    _limit(max_index)
    if search is None:
        search = _Search(max_candidates)
    indices,counts,hnfs = [],[],[]
    left = max_index
    for i,block in enumerate(blocks):
        start = 1 if i==0 else _first_threshold(
            blocks[i-1],indices[-1],block,left)
        for q in range(start,left+1):
            count,h = search.options(block,q)
            if count:
                indices.append(q)
                counts.append(count)
                hnfs.append(h)
                left //= q
                break
        else:
            raise ValueError("No feasible block flag within index cap")
    return tuple(indices),tuple(counts),tuple(hnfs)


def _block_matrix(hnfs,ranks):
    n = ranks[-1]
    h = [[0]*n for _ in range(n)]
    for s,b in zip(ranks,hnfs):
        for i,row in enumerate(b):
            for j,x in enumerate(row):
                h[s+i][s+j] = x
    return tuple(tuple(row) for row in h)


def _multiplicity(indices,counts,ranks):
    return prod(c*q**(ranks[-1]-t)
                for q,c,t in zip(indices,counts,ranks[1:]))


@dataclass(frozen=True)
class BlockFlagControl:
    lattice: Lattice
    basis: tuple
    ranks: tuple
    block_indices: tuple
    block_counts: tuple
    block_hnfs: tuple
    inclusion: LatticeMap
    flag: FlagCertificate

    @property
    def index(self):
        return prod(self.block_indices)

    @property
    def minimum_count(self):
        return _multiplicity(self.block_indices,self.block_counts,self.ranks)

    def verify(self,*,max_candidates=100_000):
        try:
            if (type(self.basis) is not tuple
                    or any(type(row) is not tuple for row in self.basis)
                    or any(type(v) is not tuple or any(type(x) is not int for x in v)
                           for v in (self.ranks,self.block_indices,self.block_counts))
                    or type(self.block_hnfs) is not tuple
                    or any(type(h) is not tuple or any(type(row) is not tuple
                          or any(type(x) is not int for x in row) for row in h)
                           for h in self.block_hnfs)
                    or type(self.inclusion) is not LatticeMap
                    or type(self.flag) is not FlagCertificate):
                return False
            b,r,blocks = _data(self.lattice,self.basis,self.ranks)
            if (self.block_indices,self.block_counts,self.block_hnfs)!=_greedy(
                    blocks,self.index,max_candidates):
                return False
            cols = matmul(transpose(b),_block_matrix(self.block_hnfs,r))
            j = self.inclusion
            return (j.target==self.lattice and j.matrix==cols
                    and j.is_isometric_embedding
                    and abs(determinant(cols))==self.index
                    and j.source.det_squared==self.index**2*self.lattice.det_squared
                    and self.flag.gram==j.source.gram
                    and self.flag.basis==units(self.lattice.rank)
                    and self.flag.ranks==r and self.flag.canonical
                    and tuple(x.det_squared for x in self.flag.quotients)==tuple(
                        q*q*block.det_squared for q,block in zip(self.block_indices,blocks)))
        except (ValueError,TypeError,AttributeError,ArithmeticError,IndexError,
                NotImplementedError):
            return False

    def dual_certificate(self,*,max_candidates=100_000):
        """Dual is an index-preserving superlattice, not a sublattice optimum."""
        if not self.verify(max_candidates=max_candidates):
            raise ValueError("Invalid block flag certificate")
        inclusion = self.inclusion.dual()
        flag = reverse_dual_flag(self.flag)
        if (not inclusion.is_isometric_embedding or
                abs(determinant(inclusion.matrix))!=self.index or not flag.canonical
                or flag.gram!=inclusion.target.gram):
            raise ArithmeticError("Dual superlattice certificate failed")
        return inclusion,flag


def control_block_flag(lattice,basis,ranks,*,max_index=128,max_candidates=100_000):
    """Global minimum if successful; rank at most eight, blocks one/two."""
    b,r,blocks = _data(lattice,basis,ranks)
    indices,counts,hnfs = _greedy(blocks,max_index,max_candidates)
    cols = matmul(transpose(b),_block_matrix(hnfs,r))
    gram = _gram(lattice,transpose(cols))
    sub = Lattice("block-controlled-"+lattice.name,gram)
    entry = LatticeMap(sub,lattice,cols)
    flag = certify_flag(gram,units(lattice.rank),r)
    c = BlockFlagControl(lattice,b,r,indices,counts,hnfs,entry,flag)
    if not c.verify(max_candidates=max_candidates):
        raise ArithmeticError("Block flag certificate failed")
    return c


def block_count_at_index(lattice,basis,ranks,m,*,max_candidates=100_000):
    """Fixed-index count by block factorization and planar HNF tests."""
    _,r,blocks = _data(lattice,basis,ranks)
    return _count(blocks,r,m,_Search(max_candidates))


def _count(blocks,r,m,search):
    _limit(m)

    # Distinct earlier factorizations can reach the same suffix state.
    # Its count depends only on the remaining index and preceding block
    # index; count each state's work once while retaining each prefix's
    # multiplicity in its caller. The cache is local to this budgeted search.
    @cache
    def visit(i,left,p):
        search.tick()
        if i==len(blocks):
            return int(left==1)
        total = 0
        for q in ((left,) if i==len(blocks)-1 else divisors(left)):
            if i and not _ordered(blocks[i-1],p,blocks[i],q):
                continue
            count,_ = search.options(blocks[i],q)
            if count:
                total += count*q**(r[-1]-r[i+1])*visit(i+1,left//q,q)
        return total

    return visit(0,m,1)


def controlled_block_agreement(domain,basis,ranks,*,max_index=128,max_candidates=100_000):
    if (type(domain) is not SaturatedAgreementDomain or not domain.verify()
            or not domain.rank):
        raise ValueError("Expected verified positive agreement domain")
    c = control_block_flag(domain.inclusion.source,basis,ranks,max_index=max_index,
                           max_candidates=max_candidates)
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
        raise ArithmeticError("Block agreement realization mismatch")
    return c,a


def worked_example():
    g = ((4,2,0,0),(2,2,0,0),(0,0,4,2),(0,0,2,2))
    return control_block_flag(Lattice("mixed-block",g),units(4),(0,1,3,4))


def main():
    c = worked_example()
    assert c.verify()
    print("Block indices:",c.block_indices,"index:",c.index)
    print("Number of minimizers:",c.minimum_count)
    print("Squared quotient covolumes:",tuple(str(q.det_squared) for q in c.flag.quotients))
    assert block_count_at_index(c.lattice,c.basis,c.ranks,c.index)==c.minimum_count
    entry,flag = c.dual_certificate()
    print("Dual superlattice ranks:",flag.ranks)
    from .agreement_filtration import reversal_example
    from .symbolic_maps import prove_equal
    d = reversal_example((4,1,4,1,9),(0,0,0,0,1))
    b = tuple(d.kernel.coordinates(v) for v in units(5)[:4])
    f,a = controlled_block_agreement(d,b,(0,1,3,4))
    assert f.index==12 and a.verify()
    assert prove_equal(*d.composition.restricted_expressions(
        a.kernel_inclusion.then(d.inclusion)))


if __name__ == "__main__":
    main()
