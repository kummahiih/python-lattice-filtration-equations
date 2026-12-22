"""XCIV: exact exterior geometry in ordered coefficient bases.

Exterior coordinates use increasing zero-based subsets. The signed
complement is in the dual coefficient basis, not a metric Hodge star.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import combinations, islice
from math import comb, gcd
from .dual_examples import RationalStage, determinant, restricted_gram
from .filtration import Stage
from .transformations import Lattice, LatticeMap


def _budget(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer budget")


def _grade(n, k):
    if type(k) is not int or not 0 <= k <= n:
        raise ValueError("Expected an exterior grade between zero and rank")


def _support(index, n, k):
    s = tuple(islice(index,k+1))
    if (len(s) != k or any(type(i) is not int or not 0 <= i < n for i in s)
            or any(a >= b for a,b in zip(s,s[1:]))):
        raise ValueError("Expected an increasing support of the specified grade")
    return s


def _rows(vectors, n, k):
    rows = tuple(tuple(islice(v,n+1)) for v in islice(vectors,k+1))
    if len(rows) != k or any(len(v) != n for v in rows):
        raise ValueError("Wrong number or dimension of vectors")
    if any(type(x) not in (int,F) for v in rows for x in v):
        raise ValueError("Expected exact rational coordinates")
    return tuple(tuple(map(native_fraction,v)) for v in rows)


def _minor(a, i, j):
    return determinant(tuple(tuple(a[r][c] for c in j) for r in i))


@dataclass(frozen=True)
class ExteriorPower:
    """Compound metric evaluated by minors, without materializing the power."""
    lattice: Lattice
    grade: int

    def __post_init__(self):
        if not isinstance(self.lattice,Lattice):
            raise TypeError("Expected a Lattice")
        _grade(self.lattice.rank,self.grade)

    @property
    def rank(self):
        return comb(self.lattice.rank,self.grade)

    @property
    def determinant_exponent(self):
        return comb(self.lattice.rank-1,self.grade-1) if self.grade else 0

    @property
    def determinant_factors(self):
        return ((self.lattice.det_squared,self.determinant_exponent),)

    def det_squared(self, *, max_bits=1_000_000):
        _budget(max_bits)
        d,e = self.determinant_factors[0]
        if d == 1 or e == 0:
            return F(1)
        if e*max(d.numerator.bit_length(),d.denominator.bit_length())+1 > max_bits:
            raise ValueError("Determinant expansion exceeds bit budget")
        return d**e

    def supports(self, *, max_coordinates=4096):
        _budget(max_coordinates)
        if self.rank > max_coordinates:
            raise ValueError("Exterior coordinate count exceeds budget")
        return combinations(range(self.lattice.rank),self.grade)

    def gram_entry(self, left, right):
        n,k = self.lattice.rank,self.grade
        i,j = _support(left,n,k),_support(right,n,k)
        return _minor(self.lattice.gram,i,j)

    def materialize(self, *, name="exterior", max_entries=4096):
        _budget(max_entries)
        if self.rank**2 > max_entries:
            raise ValueError("Compound matrix exceeds entry budget")
        s = tuple(self.supports(max_coordinates=max_entries))
        return Lattice(name,tuple(tuple(self.gram_entry(i,j) for j in s) for i in s))

    def wedge(self, vectors, *, max_coordinates=4096):
        """Sparse signed minors of a row list of ordered vectors."""
        n,k = self.lattice.rank,self.grade
        rows = _rows(vectors,n,k)
        return {s:v for s in self.supports(max_coordinates=max_coordinates)
                if (v := _minor(rows,range(k),s))}

    def volume_squared(self, vectors):
        """Direct Gram determinant; no exterior coordinate enumeration."""
        rows = _rows(vectors,self.lattice.rank,self.grade)
        return determinant(restricted_gram(self.lattice.gram,rows))

    def _coefficients(self, coordinates):
        n,k = self.lattice.rank,self.grade
        out = {}
        for s,x in coordinates.items():
            if type(s) is not tuple:
                raise ValueError("Expected immutable tuple coordinate supports")
            s = _support(s,n,k)
            if type(x) not in (int,F):
                raise ValueError("Expected exact rational exterior coefficients")
            if x:
                out[s] = native_fraction(x)
        return out

    def inner(self, left, right, *, max_pairs=1_000_000):
        _budget(max_pairs)
        a,b = self._coefficients(left),self._coefficients(right)
        if len(a)*len(b) > max_pairs:
            raise ValueError("Exterior pairing exceeds pair budget")
        return sum((x*y*self.gram_entry(i,j)
                    for i,x in a.items() for j,y in b.items()),F(0))

    def norm_squared(self, coordinates, *, max_pairs=1_000_000):
        return self.inner(coordinates,coordinates,max_pairs=max_pairs)

    def is_primitive(self, coordinates):
        """GCD-one integral exterior vector; does not test decomposability."""
        a = self._coefficients(coordinates)
        if any(x.denominator != 1 for x in a.values()):
            return False
        return gcd(*(int(x) for x in a.values())) == 1

    def signed_complement(self, coordinates):
        """Send e_I to sign(I,I^c) e^*_{I^c} in the dual coefficient basis."""
        n = self.lattice.rank
        a = self._coefficients(coordinates)
        return {tuple(i for i in range(n) if i not in s):
                (-1)**sum(i-j for j,i in enumerate(s))*x for s,x in a.items()}

    def dual(self):
        return ExteriorPower(self.lattice.dual(),self.grade)


def exterior_map(mapping, grade, *, max_entries=4096):
    """Induced integral map, in lexicographic increasing-support order.

    Grade must exist in both source and target; grade zero is the identity.
    """
    if not isinstance(mapping,LatticeMap):
        raise TypeError("Expected a LatticeMap")
    source,target = ExteriorPower(mapping.source,grade),ExteriorPower(mapping.target,grade)
    _budget(max_entries)
    if max(source.rank**2,target.rank**2,source.rank*target.rank) > max_entries:
        raise ValueError("Exterior map or metric exceeds entry budget")
    ss = tuple(source.supports(max_coordinates=max_entries))
    ts = tuple(target.supports(max_coordinates=max_entries))
    return LatticeMap(source.materialize(name=f"exterior:{grade}:{mapping.source.name}",max_entries=max_entries),
                      target.materialize(name=f"exterior:{grade}:{mapping.target.name}",max_entries=max_entries),
                      tuple(tuple(_minor(mapping.matrix,i,j) for j in ss) for i in ts))


@dataclass(frozen=True)
class StageVolume:
    rank: int
    det_squared: F
    quotient_det_squared: F | None


def filtration_volumes(lattice, stages, *, max_coordinates=4096):
    """Verify supplied saturated prefix stages and their exterior volumes.

    This checks a flag and its metric ledger, not canonicality. Stages
    must use the existing row-basis Stage/RationalStage convention.
    """
    if not isinstance(lattice,Lattice):
        raise TypeError("Expected a Lattice")
    _budget(max_coordinates)
    n = lattice.rank
    stages = tuple(islice(stages,n+2))
    if not 2 <= len(stages) <= n+1 or any(
            type(s) not in (Stage,RationalStage) or type(s.basis) is not tuple
            or any(type(row) is not tuple for row in s.basis)
            or type(s.det_squared) not in (int,F)
            or type(s.quotient_rank) is not int
            or (s.quotient_det_squared is not None
                and type(s.quotient_det_squared) not in (int,F))
            for s in stages):
        raise ValueError("Expected exact immutable stage records")
    if stages[0].rank != 0 or stages[-1].rank != n:
        raise ValueError("Expected a full flag from zero to the ambient lattice")
    full = _rows(stages[-1].basis,n,n)
    if any(x.denominator != 1 for row in full for x in row) or abs(determinant(full)) != 1:
        raise ValueError("Full adapted basis must be integral and unimodular")
    result = []
    for i,s in enumerate(stages):
        k = s.rank
        if not 0 <= k <= n or (i and k <= result[-1].rank):
            raise ValueError("Flag ranks must strictly increase")
        rows = _rows(s.basis,n,k)
        if rows != full[:k]:
            raise ValueError("Expected prefixes of the full adapted basis")
        p = ExteriorPower(lattice,k)
        w = p.wedge(rows,max_coordinates=max_coordinates)
        d = p.volume_squared(rows)
        if not p.is_primitive(w) or p.norm_squared(w) != d:
            raise ArithmeticError("Exterior volume or primitivity check failed")
        q = d/result[-1].det_squared if i else None
        if s.det_squared != d or s.quotient_det_squared != q or s.quotient_rank != (k-result[-1].rank if i else 0):
            raise ValueError("Supplied filtration determinant ledger does not match")
        result.append(StageVolume(k,d,q))
    return tuple(result)


def main():
    L = Lattice("oblique",((2,1,0),(1,3,0),(0,0,4)))
    p = ExteriorPower(L,2)
    print("rank:",p.rank,"determinant factors:",p.determinant_factors)
    w = p.wedge(((1,1,0),(0,1,1)))
    print("oriented area coordinates:",w,"area squared:",p.norm_squared(w))
    assert p.norm_squared(w) == p.volume_squared(((1,1,0),(0,1,1)))


if __name__ == "__main__":
    main()
