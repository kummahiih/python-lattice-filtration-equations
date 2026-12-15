"""CLIX and CLXI. Gauss factors on products of odd prime fields and F_9.

Coefficients are in increasing power order modulo the cyclotomic polynomial
of the common order. The free rectangular block multiplies the corner sum.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import gcd, isqrt, lcm, prod

from sympy import Poly, Symbol, ZZ, cyclotomic_poly, primitive_root

from .weighted_kernels import MeasuredSet, WeightedKernel


_Z = Symbol("z")


@dataclass(frozen=True)
class PrimePlace:
    """On F_p, chi(g) = exp(2 pi i power/(p-1)) for the least primitive root g.

    The additive character is x -> exp(2 pi i additive*x/p).
    Both characters are required to be nontrivial.
    """
    degree = 1
    prime: int
    power: int
    additive: int = 1

    def __post_init__(self):
        p = self.prime
        if (type(p) is not int or p < 3 or p % 2 == 0
                or any(p % d == 0 for d in range(3, isqrt(p)+1, 2))):
            raise ValueError("Expected an odd prime")
        if type(self.power) is not int or not 1 <= self.power < p-1:
            raise ValueError("Use a nontrivial character power in 1,...,p-2")
        if type(self.additive) is not int or not 1 <= self.additive < p:
            raise ValueError("Use an additive unit in 1,...,p-1")

    @property
    def order(self):
        return (self.prime-1) // gcd(self.power, self.prime-1)


@dataclass(frozen=True)
class NinePlace:
    """On F_3[i] with i^2=-1, chi(1+i) = exp(2 pi i power/8).

    The frequency pair (a,b) represents a+b*i in the trace pairing.
    """
    prime = 3
    degree = 2
    power: int
    additive: tuple = (1, 0)

    def __post_init__(self):
        if type(self.power) is not int or not 1 <= self.power <= 7:
            raise ValueError("Use a nontrivial character power in 1,...,7")
        if (type(self.additive) is not tuple or len(self.additive) != 2
                or any(type(x) is not int or not 0 <= x < 3 for x in self.additive)
                or self.additive == (0, 0)):
            raise ValueError("Expected a nonzero pair of canonical residues modulo three")

    @property
    def order(self):
        return 8 // gcd(self.power, 8)

    @property
    def descends_by_norm(self):
        return self.power == 4


def crt_places(characters, additive=1):
    """Split exp(2 pi i additive*x/N), N a product of distinct odd primes.

    Supply (prime, multiplicative power) pairs. The local frequency uses
    the inverse of N/p at p. Repeated primes instead require explicit places
    for a product ring, which is not the residue ring modulo their product.
    """
    places = tuple(PrimePlace(p, k) for p, k in characters)
    if not places or len({v.prime for v in places}) != len(places):
        raise ValueError("Expected distinct primes for squarefree CRT")
    modulus = prod(v.prime for v in places)
    if type(additive) is not int or gcd(additive, modulus) != 1:
        raise ValueError("Expected an additive unit modulo the product")
    return tuple(PrimePlace(v.prime, v.power,
                            additive * pow(modulus//v.prime, -1, v.prime) % v.prime)
                 for v in places)


@lru_cache(maxsize=32)
def _modulus(order):
    return cyclotomic_poly(order, _Z, polys=True)


def _coefficients(poly, modulus):
    reduced = poly.rem(modulus)
    return tuple(int(reduced.nth(i)) for i in range(modulus.degree()))


def _sum_roots(counts):
    return Poly.from_list(list(reversed(counts)), _Z, domain=ZZ)


def _characters(place, order):
    """Signed powers of the common root. Absorb the redundant factor two."""
    p = place.prime
    g = int(primitive_root(p))
    exponents = [None]*p
    x = 1
    step = (2 * place.power * order)//(p-1)
    for i in range(p-1):
        e = (i*step) % (2*order)
        # For odd order and odd e, zeta_(2*order)^e = -zeta_order^((e+order)/2).
        exponents[x] = (-1, (e+order)//2) if e % 2 else (1, e//2)
        x = (x*g) % p
    return exponents


def _scalar_counts(place, order):
    counts = [0]*order
    if type(place) is NinePlace:
        a, b = place.additive
        x, y = 1, 0
        for j in range(8):
            # Character at (1+i)^j. For power four only the sign is needed.
            tr = 2*(a*x - b*y) % 3
            if place.descends_by_norm:
                counts[tr*(order//3)] += (-1)**j
            else:
                e = (j*place.power*order)//8
                counts[(e + tr*(order//3)) % order] += 1
            x, y = (x-y) % 3, (x+y) % 3
    else:
        exponents = _characters(place, order)
        for x in range(1, place.prime):
            sign, e = exponents[x]
            counts[(e + x*place.additive*(order//place.prime)) % order] += sign
    return counts


def _power(base, exponent, modulus):
    result = Poly(1, _Z, domain=ZZ)
    while exponent:
        if exponent % 2:
            result = (result*base).rem(modulus)
        exponent //= 2
        if exponent:
            base = (base*base).rem(modulus)
    return result


@dataclass(frozen=True)
class GaussScale:
    """Finite scalar for t by t corners and n by t free blocks.

    Each entry in places is one factor of the product ring. Repetition
    is allowed. max_order bounds materialization of cyclotomic coefficients.
    """
    places: tuple
    t: int
    n: int = 0
    max_order: int = 2048

    def __post_init__(self):
        places = tuple(self.places)
        if not places or any(type(v) not in (PrimePlace, NinePlace) for v in places):
            raise ValueError("Expected one or more PrimePlace or NinePlace factors")
        if any(type(x) is not int or x < 0 for x in (self.t, self.n)):
            raise ValueError("Expected nonnegative integer block sizes")
        if type(self.max_order) is not int or self.max_order < 1:
            raise ValueError("Expected a positive order budget")
        object.__setattr__(self, "places", places)

    @property
    def q(self):
        return prod(v.prime**v.degree for v in self.places)

    @property
    def order(self):
        m = lcm(*(lcm(v.prime, v.order) for v in self.places))
        return m//2 if m % 4 == 2 else m

    @property
    def exponent(self):
        """The squared absolute value of the raw multiplier is q**exponent."""
        return self.t * (self.t + 2*self.n)

    def _modulus(self):
        if self.order > self.max_order:
            raise ValueError("Cyclotomic order exceeds the materialization budget")
        return _modulus(self.order)

    def corner(self):
        """Unnormalized corner at the identity, before the free-block factor."""
        modulus = self._modulus()
        order = self.order
        gauss = Poly(1, _Z, domain=ZZ)
        for v in self.places:
            counts = _scalar_counts(v, order)
            gauss = (gauss*_sum_roots(counts)).rem(modulus)
        power = _power(gauss, self.t, modulus)
        return _coefficients(power * self.q**(self.t*(self.t-1)//2), modulus)

    def raw(self):
        """Return the coefficients of the complete finite multiplier."""
        corner = self.corner()
        free = self.q**(self.n*self.t)
        return tuple(free*c for c in corner)

    def operator(self, *, inverse=False):
        """Typed multiplication by the raw scalar or its exact inverse.

        Use the integral power basis of Z[zeta_order]. Unit point masses
        implement ordinary matrix composition on these coordinates.
        """
        if type(inverse) is not bool:
            raise ValueError("Expected a Boolean inverse selector")
        values = self.raw()
        order, modulus = self.order, self._modulus()
        d = len(values)
        factor = 1
        if inverse:
            # Complex conjugation sends z^j to z^(-j).
            counts = [0]*order
            for j, a in enumerate(values):
                counts[-j % order] = a
            values = _coefficients(_sum_roots(counts), modulus)
            factor = self.q**self.exponent
        columns = []
        relation = tuple(int(modulus.nth(j)) for j in range(d))
        for _ in range(d):
            columns.append(tuple(Fraction(x, factor) for x in values))
            # Multiply by z, replacing its d-th power by the defining relation.
            values = tuple(x - values[-1]*a for x, a in zip((0, *values[:-1]), relation))
        space = MeasuredSet(f"Cyclotomic order {order}", tuple(f"z^{j}" for j in range(d)),
                            (1,)*d)
        return WeightedKernel(space, space, tuple(zip(*columns)))


def direct_corner(place, t, frequency=None, *, max_matrices=250_000, max_order=2048):
    """Reference sum over all p^(t^2) matrices with positive trace tr(F X).

    The default frequency is the identity. Singular X contributes zero.
    The hard work is independent of triangular averaging and scalar powering.
    """
    if type(place) is not PrimePlace or type(t) is not int or t < 0:
        raise ValueError("Expected a prime-field place and a nonnegative rank")
    if type(max_matrices) is not int or max_matrices < 1:
        raise ValueError("Expected a positive enumeration budget")
    p = place.prime
    if t*t >= max_matrices.bit_length() or p**(t*t) > max_matrices:
        raise ValueError("Direct matrix enumeration exceeds budget")
    scale = GaussScale((place,), t, max_order=max_order)
    order, modulus = scale.order, scale._modulus()
    if frequency is None:
        frequency = tuple(tuple(int(i == j) for j in range(t)) for i in range(t))
    f = tuple(tuple(row) for row in frequency)
    if (len(f) != t or any(len(row) != t for row in f)
            or any(type(x) is not int or not 0 <= x < p for row in f for x in row)):
        raise ValueError("Expected a square frequency matrix of canonical residues")
    terms = []
    for perm in permutations(range(t)):
        inversions = sum(perm[i] > perm[j] for i in range(t) for j in range(i+1, t))
        terms.append(((-1)**inversions, tuple(t*i + j for i, j in enumerate(perm))))
    trace = [(t*j+i, a) for i, row in enumerate(f) for j, a in enumerate(row) if a]
    counts = [0]*order
    exponents = _characters(place, order)
    for matrix in product(range(p), repeat=t*t):
        det = sum(sign*prod(matrix[j] for j in indices) for sign, indices in terms) % p
        if det:
            tr = sum(a*matrix[k] for k, a in trace)
            sign, e = exponents[det]
            counts[(e + tr*place.additive*(order//p)) % order] += sign
    return _coefficients(_sum_roots(counts), modulus)


def main():
    v = PrimePlace(3, 1)
    for t in (1, 2, 3):
        scale = GaussScale((v,), t, 1)
        if scale.corner() != direct_corner(v, t):
            raise ArithmeticError("Direct determinant sum disagrees")
        print("Rank, corner, raw, inverse denominator", t, scale.corner(), scale.raw(),
              scale.operator(inverse=True).cleared().denominator)
    places = crt_places(((3, 1), (7, 3)))
    print("Local frequencies modulo 21", tuple(v.additive for v in places))


if __name__ == "__main__":
    main()
