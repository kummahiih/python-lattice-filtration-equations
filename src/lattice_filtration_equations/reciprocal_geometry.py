"""XCV: exact reciprocal periods, motif densities and Gaussian bounds.

Rational Euclidean ambient coordinates; reciprocal periods use the
pairing-one convention. All density comparisons use exact squared values.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from functools import cached_property
from itertools import islice, product
from math import ceil, lcm
from .advanced_examples import matmul, transpose
from .dual_examples import inverse
from .transformations import Lattice


def _positive_int(value):
    if type(value) is not int or value < 1:
        raise ValueError("Expected a positive integer budget")


def _exact(value):
    if type(value) in (int,F):
        return native_fraction(value)
    from sympy import Rational
    if isinstance(value,Rational):
        return F(int(value.p),int(value.q))
    raise ValueError("Expected exact rational coordinates")


def _vector(values, n):
    v = tuple(islice(values,n+1))
    if len(v) != n:
        raise ValueError("Wrong coordinate dimension")
    return tuple(_exact(x) for x in v)


def _dot(a,b):
    return sum((x*y for x,y in zip(a,b)),F(0))


@dataclass(frozen=True)
class PeriodGeometry:
    """Independent rational row periods, including proper ambient subspaces."""
    periods: tuple

    def __post_init__(self):
        raw = tuple(islice(self.periods,65))
        if not 1 <= len(raw) <= 64:
            raise ValueError("Expected period rank from 1 to 64")
        first = tuple(islice(raw[0],129))
        n = len(first)
        if not len(raw) <= n <= 128:
            raise ValueError("Ambient dimension must be between rank and 128")
        b = (_vector(first,n),*(_vector(row,n) for row in raw[1:]))
        L = Lattice("period",matmul(b,transpose(b)))
        object.__setattr__(self,"periods",b)
        object.__setattr__(self,"_lattice",L)

    @property
    def rank(self):
        return len(self.periods)

    @property
    def dimension(self):
        return len(self.periods[0])

    @property
    def lattice(self):
        return self._lattice

    @cached_property
    def reciprocal_periods(self):
        return matmul(inverse(self.lattice.gram),self.periods)

    def reciprocal(self):
        return PeriodGeometry(self.reciprocal_periods)

    @cached_property
    def density_squared(self):
        """One lattice point per fundamental cell in the period span."""
        return 1/self.lattice.det_squared

    def ambient(self, coordinates):
        c = _vector(coordinates,self.rank)
        return tuple(_dot(c,col) for col in transpose(self.periods))

    def coordinates(self, point):
        """Exact span coordinates; reject points outside the period span."""
        x = _vector(point,self.dimension)
        c = tuple(_dot(v,x) for v in self.reciprocal_periods)
        if self.ambient(c) != x:
            raise ValueError("Point is outside the period span")
        return c

    def coset(self, point):
        """Canonical half-open coefficient representative modulo the periods."""
        return tuple(x % 1 for x in self.coordinates(point))

    def motif_cosets(self, points, *, max_points=4096):
        """Deduplicate positions modulo periods, ignoring any species labels."""
        _positive_int(max_points)
        out = set()
        for i,p in enumerate(islice(points,max_points+1)):
            if i == max_points:
                raise ValueError("Motif exceeds point budget")
            out.add(self.coset(p))
        if not out:
            raise ValueError("Expected a nonempty motif")
        return tuple(sorted(out))

    def motif_density_squared(self, points, *, max_points=4096):
        count = len(self.motif_cosets(points,max_points=max_points))
        return count**2*self.density_squared

    def character_phase(self, point, reciprocal_index):
        """Exact phase in turns modulo one, before the complex exponential."""
        c = self.coordinates(point)
        k = tuple(islice(reciprocal_index,self.rank+1))
        if len(k) != self.rank or any(type(x) is not int for x in k):
            raise ValueError("Expected integer reciprocal indices")
        return _dot(c,k) % 1

    def reciprocal_filtrations(self, *, max_candidates=1_000_000):
        """Independently solve the primal and dual flags, rank at most three."""
        from .crystal_filtration import canonical_small_filtration
        g = self.lattice.gram
        p = canonical_small_filtration(g,max_candidates=max_candidates)
        d = canonical_small_filtration(inverse(g),max_candidates=max_candidates)
        D = self.lattice.det_squared
        if d.rank_minima != tuple(x/D for x in reversed(p.rank_minima)):
            raise ArithmeticError("Reciprocal minimum profile mismatch")
        if d.vertices != tuple(self.rank-k for k in reversed(p.vertices)):
            raise ArithmeticError("Reciprocal filtration rank mismatch")
        for a,b in zip(reversed(p.stages),d.stages):
            if a.det_squared/D != b.det_squared:
                raise ArithmeticError("Annihilator volume mismatch")
            if any(_dot(u,v) for u in a.basis for v in b.basis):
                raise ArithmeticError("Reciprocal stages do not annihilate")
        if tuple((a.quotient_rank,1/a.quotient_det_squared)
                 for a in reversed(p.stages[1:])) != tuple(
                     (b.quotient_rank,b.quotient_det_squared) for b in d.stages[1:]):
            raise ArithmeticError("Reciprocal quotient mismatch")
        return p,d


def crystal_position_density_squared(crystal, *, max_points=4096):
    """Density of distinct periodic endpoint positions in one rational span."""
    from .crystal import PeriodicCrystal
    from .geometry import generator_vectors
    if not isinstance(crystal,PeriodicCrystal):
        raise TypeError("Expected a PeriodicCrystal")
    return PeriodGeometry(crystal.periods).motif_density_squared(
        generator_vectors(crystal.motif),max_points=max_points)


@dataclass(frozen=True)
class GaussianDensityBounds:
    """Relative mass bounds at exp(-pi*s^2/scale) = base."""
    scale: int
    base: F
    density_squared: F
    centered_lower: F
    upper: F

    @property
    def shifted_lower(self):
        return max(F(0),2-self.upper)

    @property
    def delta_upper(self):
        return self.upper-1


def gaussian_density_bounds(lattice, base, *, radius=0,
                            max_candidates=100_000,max_power_bits=1_000_000):
    """Certify normalized Gaussian density relative to inverse covolume.

    Width s is specified implicitly by base = exp(-pi*s^2/scale).
    The reciprocal box is exact; its omitted tail is bounded using
    scale*G^-1 >= I and a product of one-dimensional geometric tails.
    No approximation of pi, logarithms, exponentials or infinite sums.
    """
    if not isinstance(lattice,Lattice) or not 1 <= lattice.rank <= 64:
        raise ValueError("Expected a lattice of rank from 1 to 64")
    if type(base) not in (int,F) or not 0 < base < 1:
        raise ValueError("Expected rational base strictly between zero and one")
    if type(radius) is not int or radius < 0:
        raise ValueError("Expected a nonnegative integer radius")
    _positive_int(max_candidates)
    _positive_int(max_power_bits)
    n = lattice.rank
    if (2*radius+1)**n > max_candidates:
        raise ValueError("Reciprocal box exceeds candidate budget")
    q = native_fraction(base)
    g = lattice.gram
    h = inverse(g)
    den = lcm(*(x.denominator for row in h for x in row))
    # lambda_min(G^-1) >= 1/trace(G).
    scale = den*max(1,ceil(sum(g[i][i] for i in range(n))/den))
    H = tuple(tuple(int(scale*x) for x in row) for row in h)
    bits = max(q.numerator.bit_length(),q.denominator.bit_length())

    def power(e):
        if e < 0:
            raise ArithmeticError("Negative squared norm exponent")
        if e*bits+1 > max_power_bits:
            raise ValueError("Gaussian power exceeds bit budget")
        return q**e

    # q^(j^2) tail from j=radius+1 has successive ratio <= q^(2r+3).
    partial_line = 1+2*sum((power(j*j) for j in range(1,radius+1)),F(0))
    tail_line = 2*power((radius+1)**2)/(1-power(2*radius+3))
    theta = partial_line+tail_line
    partial = F(0)
    for x in product(range(-radius,radius+1),repeat=n):
        exponent = sum(x[i]*H[i][j]*x[j] for i in range(n) for j in range(n))
        partial += power(exponent)
    # Union bound for the complement of the box; each coordinate tail
    # is bounded separately. theta**n is an independent global bound.
    upper = min(theta**n,partial+n*tail_line*theta**(n-1))
    return GaussianDensityBounds(scale,q,1/lattice.det_squared,partial,upper)


def main():
    p = PeriodGeometry(((2,0,0),(1,3,0)))
    print("reciprocal:",p.reciprocal_periods,"density squared:",p.density_squared)
    print("two distinct motif sites:",p.motif_density_squared(((0,0,0),(2,0,0),(1,0,0))))
    b = gaussian_density_bounds(Lattice("line",((4,),)),F(1,16),radius=1)
    print("Gaussian width scale:",b.scale,"centered:",b.centered_lower,"upper:",b.upper)
    assert p.reciprocal().reciprocal() == p


if __name__ == "__main__":
    main()
