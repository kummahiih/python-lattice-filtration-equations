"""DSP I. Exact record and port lattices of a sampled one-pole filter.

A sample is an integer in units of one input step. The initial state is
zero and the state is never rounded. Basis vectors are returned as rows.
"""
from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from ._rational import native_fraction


def _samples(xs: Iterable[int]) -> tuple[int, ...]:
    values = tuple(xs)
    if any(type(x) is not int for x in values):
        raise ValueError("input samples must be integers")
    return values


def _size(n: int) -> range:
    if type(n) is not int or n < 1:
        raise ValueError("the record length must be a positive integer")
    return range(n)


def _exact(value: int | Fraction) -> Fraction:
    if type(value) not in (int, Fraction):
        raise ValueError("a port value must be an integer or Fraction")
    return native_fraction(value)


@dataclass(frozen=True)
class OnePole:
    """A stable RC pole p/q in lowest terms, with unity DC gain."""

    p: int
    q: int

    def __post_init__(self):
        if (type(self.p) is not int or type(self.q) is not int
                or not 0 < self.p < self.q or gcd(self.p, self.q) != 1):
            raise ValueError("expected coprime integers 0 < p < q")

    @property
    def pole(self) -> Fraction:
        return Fraction(self.p, self.q)

    def reflect(self, u: int | Fraction, y: int | Fraction) -> tuple[Fraction, Fraction]:
        """Map (scaled drive, old state) to (backward output, new state)."""
        a, u, y = self.pole, _exact(u), _exact(y)
        v = u + a*y
        return y - a*v, v

    def ports(self, x: int | Fraction, y: int | Fraction) -> tuple[Fraction, Fraction]:
        """Apply the input gain and return (new state, backward output)."""
        g, v = self.reflect((1-self.pole)*_exact(x), y)
        return v, g

    def outputs(self, xs: Iterable[int]) -> tuple[Fraction, ...]:
        """Chronological end-of-interval states, excluding the initial zero."""
        y = Fraction(0)
        result = []
        for x in _samples(xs):
            y, _ = self.ports(x, y)
            result.append(y)
        return tuple(result)

    def residue(self, xs: Iterable[int]) -> int:
        """Class in Z/q^N, using the terminal numerator before gain q-p."""
        value, modulus = 0, 1
        for x in _samples(xs):
            value = self.p*value + modulus*x
            modulus *= self.q
        # Reducing earlier loses carries when the modulus grows at the next step.
        return value % modulus

    def coordinates(self, xs: Iterable[int]) -> tuple[int, ...] | None:
        """Solve x_i = q w_i - p w_(i-1) by integral forward substitution."""
        w = 0
        result = []
        for x in _samples(xs):
            w, remainder = divmod(x + self.p*w, self.q)
            if remainder:
                return None
            result.append(w)
        return tuple(result)

    def input_basis(self, n: int) -> tuple[tuple[int, ...], ...]:
        """Basis of input words with integral terminal state."""
        indices = _size(n)
        return tuple(tuple(self.q if j == i else -self.p if j == i+1 else 0
                           for j in indices) for i in indices)

    def output_basis(self, n: int) -> tuple[tuple[Fraction, ...], ...]:
        """Impulse responses spanning all output records from integer words."""
        indices = _size(n)
        a = self.pole
        response = [1-a]
        for _ in range(n-1):
            response.append(a*response[-1])
        return tuple((Fraction(0),)*i + tuple(response[:n-i]) for i in indices)

    def port_basis(self) -> tuple[tuple[int, int], tuple[int, int]]:
        """Integral incoming (u,y) pairs whose reflected pair is integral."""
        return ((self.q, 0), (-self.p, self.q))

    def port_gram(self) -> tuple[tuple[int, int], tuple[int, int]]:
        """Gram of the port basis in the metric diag(1, 1 - pole^2)."""
        p, q = self.p, self.q
        return ((q*q, -p*q), (-p*q, q*q))


def record_indices(sections: Iterable[OnePole]) -> tuple[int, int]:
    """Indices for integral last state and integral whole trace, respectively.

    The pole can change from one held interval to the next. The empty
    experiment imposes no conditions. No signal enumeration is needed.
    """
    endpoint = trace = 1
    for section in sections:
        if not isinstance(section, OnePole):
            raise ValueError("expected one OnePole per sample")
        endpoint = section.q * (endpoint // gcd(section.p, endpoint))
        trace *= section.q
    return endpoint, trace


def main() -> None:
    from . import canonical_filtration, filtration_equations

    half = OnePole(1, 2)
    for xs in ((2, -1), (2, 0), (1, 0)):
        print(xs, "->", tuple(map(str, half.outputs(xs))),
              "residue", half.residue(xs), "coordinates", half.coordinates(xs))
    for section in (half, OnePole(3, 5), OnePole(2, 3)):
        stages = canonical_filtration(section.port_gram())
        print("pole", section.pole, "port ranks", tuple(s.rank for s in stages),
              filtration_equations(stages).chain)
    print("endpoint and trace indices", record_indices((half, OnePole(2, 3))))


if __name__ == "__main__":
    main()
