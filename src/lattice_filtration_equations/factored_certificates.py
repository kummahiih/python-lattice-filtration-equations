"""XCIX: factored integral-form witnesses and lazy exterior-tensor congruence.

Only forms with the declared product structure are represented. All
global inequalities follow from verified smaller factors, not sampled entries.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from functools import cached_property
from itertools import islice,product
from math import comb
from .transformations import Lattice,LatticeMap,matmul,transpose
from .exterior_geometry import ExteriorPower,exterior_map
from .geometric_certificates import (
    IntegralFormWitness,VerifiedForm,verify_integral_form,_certify_polygon,
    _power_product,
)
from .dual_examples import determinant


def _budget(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer budget")


def _exact(value):
    if type(value) not in (int,F):
        raise ValueError("Expected exact rational entries")
    return native_fraction(value)


def _square(rows,n):
    a = tuple(tuple(islice(row,n+1)) for row in islice(rows,n+1))
    if len(a) != n or any(len(row) != n for row in a):
        raise ValueError("Wrong factor matrix shape")
    return tuple(tuple(map(_exact,row)) for row in a)


def _support(index,n,g):
    s = tuple(islice(index,g+1))
    if (len(s) != g or any(type(i) is not int or not 0 <= i < n for i in s)
            or any(a >= b for a,b in zip(s,s[1:]))):
        raise ValueError("Expected increasing exterior support")
    return s


def _lex_rank(s,n):
    # Number of combinations preceding this support, without enumeration.
    rank,previous = 0,-1
    for j,i in enumerate(s):
        for a in range(previous+1,i):
            rank += comb(n-a-1,len(s)-j-1)
        previous = i
    return rank


@dataclass(frozen=True)
class FactoredForm:
    """A positive integral form factor, repeated in a tensor power.

    ambient=False: factor is on the grade-g exterior lattice.
    ambient=True: factor is on the ambient lattice and is lifted by
    the grade-g compound before tensoring. Bound refers to the small
    supplied factor, not to the full expanded form.
    """
    lattice: Lattice
    grade: int
    exponent: int
    bound: F
    factor: tuple
    ambient: bool = False

    def __post_init__(self):
        if not isinstance(self.lattice,Lattice) or not 1 <= self.lattice.rank <= 64:
            raise ValueError("Expected lattice rank from 1 to 64")
        n,g,m = self.lattice.rank,self.grade,self.exponent
        if type(g) is not int or not 1 <= g <= n or type(m) is not int or not 1 <= m <= 64:
            raise ValueError("Invalid exterior grade or tensor exponent")
        if type(self.ambient) is not bool:
            raise ValueError("Expected a Boolean ambient flag")
        d = n if self.ambient else comb(n,g)
        if d*d > 65536:
            raise ValueError("Small factor snapshot exceeds entry budget")
        C = _exact(self.bound)
        if C <= 0:
            raise ValueError("Expected positive factor bound")
        object.__setattr__(self,"bound",C)
        object.__setattr__(self,"factor",_square(self.factor,d))

    @property
    def exterior_rank(self):
        return comb(self.lattice.rank,self.grade)

    @property
    def rank(self):
        return self.exterior_rank**self.exponent

    @property
    def stored_entries(self):
        return len(self.factor)**2

    @property
    def bound_exponent(self):
        return self.exponent*(self.grade if self.ambient else 1)

    def verify(self,*,max_entries=4096,max_bits=1_000_000):
        """Check the small factor and derive a global full-tensor bound."""
        g = 1 if self.ambient else self.grade
        verify_integral_form(self.lattice,IntegralFormWitness(g,1,self.bound,self.factor),
                             max_entries=max_entries)
        C = _power_product(((self.bound,self.bound_exponent),),max_bits)
        return VerifiedForm(self.grade,self.exponent,self.rank,C)

    def _index(self,indices):
        s = tuple(islice(indices,self.exponent+1))
        if len(s) != self.exponent:
            raise ValueError("Expected one exterior support per tensor factor")
        return tuple(_support(i,self.lattice.rank,self.grade) for i in s)

    @cached_property
    def _factor_exterior(self):
        # Positivity/integrality are verified independently by verify().
        return ExteriorPower(Lattice("integral-factor",self.factor),self.grade)

    def entry(self,left,right,*,max_bits=1_000_000):
        """One full form entry by products of small entries or minors.

        Addresses are tuples of increasing supports in tensor-factor order.
        This is evaluation, not a proof of positive definiteness by sampling.
        """
        _budget(max_bits)
        left,right = self._index(left),self._index(right)
        p = F(1)
        for i,j in zip(left,right):
            if self.ambient:
                v = self._factor_exterior.gram_entry(i,j)
            else:
                n = self.lattice.rank
                v = self.factor[_lex_rank(i,n)][_lex_rank(j,n)]
            if not v:
                return F(0)
            if (max(p.numerator.bit_length(),p.denominator.bit_length())
                    + max(v.numerator.bit_length(),v.denominator.bit_length()) > max_bits):
                raise ValueError("Entry product exceeds bit budget")
            p *= v
        return p

    def metric_entry(self,left,right,*,max_bits=1_000_000):
        """One full metric entry, with no compound or tensor expansion."""
        _budget(max_bits)
        p = F(1)
        exterior = ExteriorPower(self.lattice,self.grade)
        for i,j in zip(self._index(left),self._index(right)):
            v = exterior.gram_entry(i,j)
            if not v:
                return F(0)
            if (max(p.numerator.bit_length(),p.denominator.bit_length())
                    + max(v.numerator.bit_length(),v.denominator.bit_length()) > max_bits):
                raise ValueError("Entry product exceeds bit budget")
            p *= v
        return p

    @property
    def determinant_factors(self):
        """Formal determinant power of the supplied small form."""
        d = determinant(self.factor)
        if self.ambient:
            e = comb(self.lattice.rank-1,self.grade-1)
        else:
            e = 1
        return ((d,e*self.exponent*(self.rank//self.exterior_rank)),)

    def materialize(self,*,max_entries=4096,max_bits=1_000_000):
        """Bounded adapter to XCVII's ordinary dense form witness."""
        _budget(max_entries)
        if self.rank**2 > max_entries:
            raise ValueError("Full form exceeds dense entry budget")
        verified = self.verify(max_entries=max_entries,max_bits=max_bits)
        supports = tuple(ExteriorPower(self.lattice,self.grade).supports(max_coordinates=max_entries))
        indices = tuple(product(supports,repeat=self.exponent))
        phi = tuple(tuple(self.entry(i,j,max_bits=max_bits) for j in indices) for i in indices)
        return IntegralFormWitness(self.grade,self.exponent,verified.bound,phi)

    def transport(self,mapping,*,max_entries=4096,max_bits=1_000_000):
        """Congruence at the small factor; never form the large tensor map."""
        if (not isinstance(mapping,LatticeMap) or mapping.source != self.lattice
                or not mapping.is_isometric_isomorphism):
            raise ValueError("Expected a compatible integral isometry")
        before = self.verify(max_entries=max_entries,max_bits=max_bits)
        inv = mapping.inverse()
        t = inv.matrix if self.ambient else exterior_map(
            inv,self.grade,max_entries=max_entries).matrix
        phi = matmul(transpose(t),matmul(self.factor,t))
        result = FactoredForm(mapping.target,self.grade,self.exponent,self.bound,phi,self.ambient)
        if result.verify(max_entries=max_entries,max_bits=max_bits) != before:
            raise ArithmeticError("Transport changed certified bound")
        return result

    def inverse_map_entry(self,mapping,left,right,*,max_bits=1_000_000):
        """One entry of the induced inverse map on the full tensor basis.

        Input supports index the original lattice (rows) and target
        lattice (columns) of the inverse. No dense inverse compound.
        """
        _budget(max_bits)
        if (not isinstance(mapping,LatticeMap) or mapping.source != self.lattice
                or not mapping.is_isometric_isomorphism):
            raise ValueError("Expected a compatible integral isometry")
        inv = mapping.inverse().matrix
        p = F(1)
        for i,j in zip(self._index(left),self._index(right)):
            v = determinant(tuple(tuple(inv[a][b] for b in j) for a in i))
            if not v:
                return F(0)
            if (max(p.numerator.bit_length(),p.denominator.bit_length())
                    + max(v.numerator.bit_length(),v.denominator.bit_length()) > max_bits):
                raise ValueError("Map entry exceeds bit budget")
            p *= v
        return p


def certify_factored_polygon(lattice,adapted_rows,ranks,forms,*,slack_factor=1,
                             max_entries=4096,max_bits=1_000_000):
    """Reuse the exact XCVII polygon ledger with a factored form verifier."""
    def verify(L,w,*,max_entries):
        if w.lattice != L:
            raise ValueError("Factored witness belongs to another lattice")
        return w.verify(max_entries=max_entries,max_bits=max_bits)
    return _certify_polygon(lattice,adapted_rows,ranks,forms,slack_factor=slack_factor,
                            max_entries=max_entries,max_bits=max_bits,
                            witness_type=FactoredForm,verify_form=verify)


def main():
    L = Lattice("diagonal",((1,0),(0,4)))
    w = FactoredForm(L,1,40,1,((1,0),(0,1)),True)
    c = certify_factored_polygon(L,((1,0),(0,1)),(0,1,2),(w,))
    print("tensor rank:",w.rank,"stored form entries:",w.stored_entries)
    print("full form entries:",w.rank**2,"exact polygon:",c.exact)
    assert c.exact


if __name__ == "__main__":
    main()
