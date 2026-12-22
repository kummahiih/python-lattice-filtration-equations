"""CIII: certified successive-length bounds from saturated flag intervals.

The derived inequalities are about Euclidean lengths, not shortest graph
routes or minimum sublattice covolumes. No vector enumeration is required.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import islice
from math import gcd
from .derived_certificates import PolygonProof
from .dual_examples import determinant
from .euclidean_minima import distance_squared
from .geometric_certificates import _power_product


def _positive(value):
    if type(value) not in (int, F):
        raise ValueError("Expected a positive exact rational")
    value = native_fraction(value)
    if value <=0:
        raise ValueError("Expected a positive exact rational")
    return value


@dataclass(frozen=True)
class WindowBound:
    """Product of squared minima from a+1 through j, raised to m, >= lower.

    This ledger is evidence only when recomputed from a checked proof.
    """
    a: int
    j: int
    exponent: int
    lower: F


@dataclass(frozen=True)
class LengthLower:
    """Formal positive lower bound lower^(1/exponent) on squared length."""
    source_rank: int
    cut: int
    method: str
    exponent: int
    lower: F

    def __post_init__(self):
        if type(self.exponent) is not int or self.exponent<=0:
            raise ValueError("Expected a positive integer root exponent")
        object.__setattr__(self,"lower",_positive(self.lower))

    def compare(self,value,*,max_bits=1_000_000):
        """Sign of this lower bound minus a positive rational value."""
        v = _positive(value)
        p = _power_product(((self.lower,1),(v,-self.exponent)),max_bits)
        return int(p>1)-int(p<1)

    def compare_bound(self,other,*,max_bits=1_000_000):
        """Compare positive roots by exact cross powers, reducing exponents."""
        if type(other) is not LengthLower:
            raise ValueError("Expected a positive formal root bound")
        g = gcd(self.exponent,other.exponent)
        p = _power_product(((self.lower,other.exponent//g),
                            (other.lower,-(self.exponent//g))),max_bits)
        return int(p>1)-int(p<1)


@dataclass(frozen=True)
class MinimaInterval:
    rank: int
    lower: LengthLower
    upper: F
    exact: bool


@dataclass(frozen=True)
class FiltrationLengthLedger:
    lattice: object
    windows: tuple
    intervals: tuple

    @property
    def exact(self):
        return all(x.exact for x in self.intervals)

    @property
    def squared_minima(self):
        if not self.exact:
            raise ValueError("Not every successive minimum is certified exact")
        return tuple(x.upper for x in self.intervals)


def _upper_family(rows,n):
    if rows is None:
        return None
    a = tuple(tuple(islice(row,n+1)) for row in islice(rows,n+1))
    if (len(a)!=n or any(len(row)!=n for row in a)
            or any(type(x) is not int for row in a for x in row)):
        raise ValueError("Expected n native integer vectors of rank n")
    if not determinant(a):
        raise ValueError("Upper witness vectors must be independent")
    return a


def _compute(proof,upper_vectors,*,max_entries,max_bits):
    if type(proof) is not PolygonProof:
        raise TypeError("Expected a replayable PolygonProof")
    p = proof.check(max_entries=max_entries,max_bits=max_bits)
    L,n = p.lattice,p.lattice.rank
    zero = (0,)*n
    # Each sorted independent family gives one upper bound per minimum.
    upper = sorted(distance_squared(L,x,zero) for x in p.adapted_rows)
    if upper_vectors is not None:
        family = _upper_family(upper_vectors,n)
        extra = sorted(distance_squared(L,x,zero) for x in family)
        upper = [min(x,y) for x,y in zip(upper,extra)]
    rank_bounds = {w.grade:(w.exponent,w.bound) for w in p.bounds}
    rank_bounds[n] = (1,1/p.determinants[-1])
    windows,intervals = [],[]
    for j in range(1,n+1):
        m,C = rank_bounds[j]
        candidates = []
        if intervals:
            # Monotonicity carries all previous valid lower bounds forward.
            candidates.append(intervals[-1].lower)
        for a,A in zip(p.ranks,p.determinants):
            if a>=j:
                break
            # Lift any rank j-a sublattice in the projected quotient by
            # adjoining F_a. Its determinant is multiplied by A.
            R = _power_product(((C,-1),(A,-m)),max_bits)
            windows.append(WindowBound(a,j,m,R))
            candidates.append(LengthLower(j,a,"monotone-product",m*(j-a),R))
            # Product of the earlier successive minima is at most the
            # product of the corresponding independently verified uppers.
            # Use individual factors so large expansions respect the budget.
            factors = ((R,1),)+tuple((v,-m) for v in upper[a:j-1])
            lower = _power_product(factors,max_bits)
            candidates.append(LengthLower(j,a,"upper-isolation",m,lower))
        best = candidates[0]
        for c in candidates[1:]:
            if c.compare_bound(best,max_bits=max_bits)>0:
                best = c
        relation = best.compare(upper[j-1],max_bits=max_bits)
        if relation>0:
            raise ArithmeticError("Certified lower bound exceeds independent upper bound")
        intervals.append(MinimaInterval(j,best,upper[j-1],relation==0))
    return FiltrationLengthLedger(L,tuple(windows),tuple(intervals))


@dataclass(frozen=True)
class FiltrationLengthCertificate:
    """Raw polygon proof plus optional independent upper family.

    check() independently replays the polygon and derives all length
    inequalities. Stored ledgers and bare rank bounds are not proof inputs.
    """
    proof: PolygonProof
    upper_vectors: tuple | None = None

    def __post_init__(self):
        if type(self.proof) is not PolygonProof:
            raise TypeError("Expected a replayable PolygonProof")
        if self.upper_vectors is not None:
            rows = tuple(tuple(islice(row,65)) for row in islice(self.upper_vectors,65))
            if not rows or len(rows)>64 or any(len(row)>64 for row in rows):
                raise ValueError("Upper family exceeds rank budget")
            object.__setattr__(self,"upper_vectors",_upper_family(rows,len(rows)))

    def check(self,*,max_entries=4096,max_bits=1_000_000):
        return _compute(self.proof,self.upper_vectors,max_entries=max_entries,max_bits=max_bits)

    def verify(self,*,max_entries=4096,max_bits=1_000_000):
        try:
            self.check(max_entries=max_entries,max_bits=max_bits)
            return True
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False


def certify_filtration_lengths(proof,upper_vectors=None,*,max_entries=4096,max_bits=1_000_000):
    c = FiltrationLengthCertificate(proof,upper_vectors)
    c.check(max_entries=max_entries,max_bits=max_bits)
    return c


def main():
    from .transformations import Lattice,identity_matrix
    from .factored_certificates import FactoredForm
    L = Lattice("diagonal",((1,0,0),(0,4,0),(0,0,9)))
    I = identity_matrix(3)
    p = PolygonProof(L,I,(0,1,2,3),
                     (FactoredForm(L,1,40,1,I),FactoredForm(L,2,40,F(1,4),I)))
    c = certify_filtration_lengths(p)
    print("exact squared minima:",c.check().squared_minima)
    assert c.verify()


if __name__ == "__main__":
    main()
