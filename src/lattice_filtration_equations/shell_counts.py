"""CXXV: exact discrete shells of orthogonal lattices by convolution."""

from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from math import isqrt, lcm

from .cell_concentration import _orthogonal_diagonal
from .transformations import Lattice


def _nonnegative(value):
    if type(value) not in (int, F):
        raise ValueError("Expected a nonnegative exact squared norm")
    value = native_fraction(value)
    if value < 0:
        raise ValueError("Expected a nonnegative exact squared norm")
    return value


def _budget(value):
    if type(value) is not int or value <= 0:
        raise ValueError("Expected a positive integer budget")
    return value


@dataclass(frozen=True)
class ShellCounts:
    """Truncated theta coefficients, with exponent k representing norm k/scale."""

    scale: int
    max_squared_norm: F
    counts: tuple

    def verify(self, lattice, *, max_degree=10_000, max_updates=2_000_000):
        """Replay the complete truncated convolution in the supplied chart."""
        try:
            if (type(self.scale) is not int or self.scale<=0
                    or type(self.max_squared_norm) not in (int,F)
                    or type(self.counts) is not tuple
                    or any(type(c) is not int or c<0 for c in self.counts)):
                return False
            return self==orthogonal_shell_counts(lattice,self.max_squared_norm,
                       max_degree=max_degree,max_updates=max_updates)
        except (ValueError,TypeError,AttributeError,ArithmeticError):
            return False

    def _exponent(self, squared_norm):
        s = _nonnegative(squared_norm)
        if s > self.max_squared_norm:
            raise ValueError("Squared norm exceeds computed range")
        return s*self.scale

    def shell_count(self, squared_norm):
        """Number of vectors with exactly the supplied squared norm."""
        k = self._exponent(squared_norm)
        return self.counts[int(k)] if k.denominator == 1 else 0

    def ball_count(self, squared_norm):
        """Number of vectors with squared norm at most the supplied bound."""
        k = self._exponent(squared_norm)
        return sum(self.counts[:int(k)+1])


def orthogonal_shell_counts(lattice, max_squared_norm, *,
                            max_degree=10_000, max_updates=2_000_000):
    """Count all shells up to an exact rational bound in an orthogonal chart.

    Clear Gram denominators, then convolve one-axis theta factors, discarding
    exponents beyond the bound. The degree budget bounds the dense coefficient
    arrays. The update budget bounds coefficient additions (not bit complexity).
    Budget exhaustion raises ValueError; no partial counts are returned.
    """
    g = _orthogonal_diagonal(lattice)
    bound = _nonnegative(max_squared_norm)
    _budget(max_degree)
    _budget(max_updates)
    scale = lcm(*(x.denominator for x in g))
    degree = int(bound*scale)
    if degree > max_degree:
        raise ValueError("Truncated theta degree exceeds budget")
    # Account for each visited coefficient, including zeros. The count is
    # known before allocating the arrays or performing any convolution.
    weights = tuple(int(scale*x) for x in g)
    work = 0
    for w in weights:
        if w > degree:
            continue
        m = isqrt(degree//w)
        # Sum_{j=0}^m (degree + 1 - w*j*j).
        work += (m+1)*(degree+1) - w*m*(m+1)*(2*m+1)//6
        if work > max_updates:
            raise ValueError("Truncated theta convolution exceeds update budget")
    counts = [1] + [0]*degree
    for w in weights:
        if w > degree:
            continue
        next_counts = [0]*(degree+1)
        for j in range(isqrt(degree//w)+1):
            shift = w*j*j
            multiplicity = 1 if j == 0 else 2
            for k in range(degree+1-shift):
                next_counts[k+shift] += multiplicity*counts[k]
        counts = next_counts
    return ShellCounts(scale, bound, tuple(counts))


def main():
    for n in (2, 4, 10, 20):
        lattice = Lattice(f"Z^{n}", tuple(
            tuple(int(i == j) for j in range(n)) for i in range(n)))
        shells = orthogonal_shell_counts(lattice, 4)
        print(f"rank {n}: shells 0..4 = {shells.counts}, "
              f"closed ball = {shells.ball_count(4)}")


if __name__ == "__main__":
    main()
