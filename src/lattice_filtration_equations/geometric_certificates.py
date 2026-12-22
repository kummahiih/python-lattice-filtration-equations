"""XCVII: exact Euclidean integral-form and degree-polygon certificates.

This is a sufficient certificate on the full tensor of exterior powers,
not the paper's general Hermitian Weyl-module construction or a solver.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import islice
from math import comb
from .dual_examples import determinant, restricted_gram
from .transformations import Lattice
from .exterior_geometry import ExteriorPower
from .tensor_geometry import tensor_power


def _budget(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer budget")


def _exact(value):
    if type(value) not in (int,F):
        raise ValueError("Expected exact rational values")
    return native_fraction(value)


def _matrix(values,n):
    rows = tuple(tuple(islice(row,n+1)) for row in islice(values,n+1))
    if len(rows) != n or any(len(row) != n for row in rows):
        raise ValueError("Wrong square matrix shape")
    return tuple(tuple(map(_exact,row)) for row in rows)


def _symmetric(a):
    return all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(i))


def _positive(a,strict):
    """Exact Schur elimination, including the zero-pivot PSD case."""
    if not _symmetric(a):
        return False
    b = [list(row) for row in a]
    for k in range(len(b)):
        p = b[k][k]
        if p < 0:
            return False
        if p == 0:
            if strict or any(b[k][j] for j in range(k+1,len(b))):
                return False
            continue
        for i in range(k+1,len(b)):
            for j in range(k+1,len(b)):
                b[i][j] -= b[i][k]*b[k][j]/p
    return True


def form_order(lower,upper,*,max_entries=4096):
    """Check lower <= upper in the symmetric Loewner order."""
    _budget(max_entries)
    rows = tuple(islice(lower,max_entries+1))
    n = len(rows)
    if not n or n*n > max_entries:
        raise ValueError("Form exceeds entry budget")
    a,b = _matrix(rows,n),_matrix(upper,n)
    if not _symmetric(a) or not _symmetric(b):
        raise ValueError("Expected symmetric forms")
    return _positive(tuple(tuple(y-x for x,y in zip(ar,br))
                           for ar,br in zip(a,b)),False)


def _power_product(factors,max_bits):
    """Exact positive rational product, with a conservative bit bound."""
    _budget(max_bits)
    # Normalize BEFORE exponentiation: int ** negative_int is a float.
    checked = []
    for d,e in factors:
        d = _exact(d)
        if d<=0 or type(e) is not int:
            raise ValueError("Expected positive exact factors and integer exponents")
        if d!=1 and e:
            checked.append((d,e))
    factors = tuple(checked)
    if 1+sum(abs(e)*max(d.numerator.bit_length(),d.denominator.bit_length())
             for d,e in factors) > max_bits:
        raise ValueError("Certificate power comparison exceeds bit budget")
    p = F(1)
    for d,e in factors:
        p *= d**e
    return p


def degree_compare(terms,threshold=1,*,max_bits=1_000_000):
    """Compare sum a_i deg_i with -log(threshold)/2, returning -1,0,+1.

    Each term is (positive squared covolume, native integer coefficient).
    Negative coefficients are permitted. Threshold is positive rational.
    """
    t = _exact(threshold)
    if t <= 0:
        raise ValueError("Expected positive threshold")
    factors = []
    for d,e in islice(terms,4097):
        d = _exact(d)
        if d <= 0 or type(e) is not int:
            raise ValueError("Expected positive determinant and integer coefficient")
        factors.append((d,e))
    if len(factors) > 4096:
        raise ValueError("Degree term budget exceeded")
    p = _power_product(factors,max_bits)
    return int(p < t)-int(p > t)


@dataclass(frozen=True)
class IntegralFormWitness:
    grade: int
    exponent: int
    bound: F
    form: tuple


@dataclass(frozen=True)
class VerifiedForm:
    grade: int
    exponent: int
    tensor_rank: int
    bound: F

    @property
    def determinant_power_lower(self):
        """For every integral rank-grade sublattice, det^exponent >= this."""
        return 1/self.bound


def verify_integral_form(lattice,witness,*,max_entries=4096):
    """Verify a supplied positive integral form <= bound times tensor Gram."""
    if type(lattice) is not Lattice or type(witness) is not IntegralFormWitness:
        raise TypeError("Expected lattice and integral-form witness")
    _budget(max_entries)
    n,k,m = lattice.rank,witness.grade,witness.exponent
    if type(k) is not int or not 1 <= k <= n or type(m) is not int or not 1 <= m <= 64:
        raise ValueError("Invalid grade or exponent (1 through 64)")
    C = _exact(witness.bound)
    if C <= 0:
        raise ValueError("Expected positive form bound")
    dim = comb(n,k)**m
    if dim*dim > max_entries:
        raise ValueError("Tensor form exceeds entry budget")
    phi = _matrix(witness.form,dim)
    if any(x.denominator != 1 for row in phi for x in row):
        raise ValueError("Form must have integral bilinear entries")
    if not _positive(phi,True):
        raise ValueError("Form must be symmetric positive definite")
    exterior = ExteriorPower(lattice,k).materialize(max_entries=max_entries)
    tensor = tensor_power(exterior,m)
    scaled = tuple(tuple(C*tensor.gram_entry(i,j) for j in range(dim))
                   for i in range(dim))
    if not form_order(phi,scaled,max_entries=max_entries):
        raise ValueError("Integral form exceeds supplied metric bound")
    return VerifiedForm(k,m,dim,C)


@dataclass(frozen=True)
class PolygonCertificate:
    ranks: tuple
    determinants: tuple
    slack_factor: F
    forms: tuple

    @property
    def exact(self):
        return self.slack_factor == 1


def certify_polygon(lattice,adapted_rows,ranks,witnesses,*,slack_factor=1,
                    max_entries=4096,max_bits=1_000_000):
    """Certify p_flag <= p_canonical <= p_flag + log(slack_factor)/2.

    All interior ranks require supplied integral forms. The flag must
    be saturated, full, and have strictly decreasing degree slopes.
    No form discovery, general SVP, or canonical-filtration search.
    """
    return _certify_polygon(lattice,adapted_rows,ranks,witnesses,slack_factor=slack_factor,
                            max_entries=max_entries,max_bits=max_bits,
                            witness_type=IntegralFormWitness,verify_form=verify_integral_form)


def _certify_polygon(lattice,adapted_rows,ranks,witnesses,*,slack_factor,
                     max_entries,max_bits,witness_type,verify_form):
    """Internal shared ledger; public wrappers supply trusted verifier implementations."""
    if type(lattice) is not Lattice or not 2 <= lattice.rank <= 64:
        raise ValueError("Expected lattice rank from 2 through 64")
    _budget(max_entries)
    _budget(max_bits)
    n = lattice.rank
    S = _exact(slack_factor)
    if S < 1:
        raise ValueError("Slack factor must be at least one")
    B = _matrix(adapted_rows,n)
    if any(x.denominator != 1 for row in B for x in row) or abs(determinant(B)) != 1:
        raise ValueError("Adapted basis must be integral and unimodular")
    r = tuple(islice(ranks,n+2))
    if (not 2 <= len(r) <= n+1 or any(type(k) is not int for k in r)
            or r[0] != 0 or r[-1] != n or any(a >= b for a,b in zip(r,r[1:]))):
        raise ValueError("Expected strictly increasing flag ranks from zero to n")
    V = tuple(determinant(restricted_gram(lattice.gram,B[:k])) for k in r)
    for a,b,c,A,D,E in zip(r,r[1:],r[2:],V,V[1:],V[2:]):
        if _power_product(((D,c-a),(A,b-c),(E,a-b)),max_bits) >= 1:
            raise ValueError("Flag degree polygon must be strictly concave at its vertices")
    forms = tuple(islice(witnesses,n))
    if (len(forms) != n-1 or any(type(w) is not witness_type for w in forms)
            or any(type(w.grade) is not int for w in forms)
            or {w.grade for w in forms} != set(range(1,n))):
        raise ValueError("Expected one form for every interior grade")
    checked = []
    j = 0
    for w in sorted(forms,key=lambda w:w.grade):
        f = verify_form(lattice,w,max_entries=max_entries)
        k,m,C = f.grade,f.exponent,f.bound
        while r[j+1] < k:
            j += 1
        a,b = r[j:j+2]
        A,D = V[j:j+2]
        # C^(b-a) A^(m(b-k)) D^(m(k-a)) <= S^(m(b-a)).
        if _power_product(((C,b-a),(A,m*(b-k)),(D,m*(k-a)),
                           (S,-m*(b-a))),max_bits) > 1:
            raise ValueError("Form bound does not certify the requested polygon slack")
        checked.append(f)
    return PolygonCertificate(r,V,S,tuple(checked))


def main():
    L = Lattice("diagonal",((1,0,0),(0,4,0),(0,0,9)))
    I = ((1,0,0),(0,1,0),(0,0,1))
    w = (IntegralFormWitness(1,1,F(1),I),IntegralFormWitness(2,1,F(1,4),I))
    c = certify_polygon(L,I,(0,1,2,3),w)
    print("exact polygon:",c.ranks,c.determinants,c.exact)
    assert c.exact


if __name__ == "__main__":
    main()
