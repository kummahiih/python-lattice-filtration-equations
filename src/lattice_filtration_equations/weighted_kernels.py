"""Exact weighted kernels between finite ordered sets and their arithmetic domains."""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm

from .arithmetic_agreement import congruence_kernel
from .saturated_agreement import integral_kernel
from .transformations import Lattice, exact_matrix, identity_matrix, matmul


@dataclass(frozen=True)
class MeasuredSet:
    """A nonempty ordered coordinate set with positive rational point masses."""

    name: str
    labels: tuple
    weights: tuple

    def __post_init__(self):
        if type(self.name) is not str or not self.name:
            raise ValueError("Expected a nonempty set name")
        if isinstance(self.labels, str):
            raise ValueError("Expected a sequence of point labels")
        labels = tuple(self.labels)
        if (not labels or any(type(s) is not str or not s for s in labels)
                or len(set(labels)) != len(labels)):
            raise ValueError("Expected distinct nonempty point labels")
        weights, = exact_matrix((self.weights,), 1, len(labels))
        if any(w <= 0 for w in weights):
            raise ValueError("Expected positive point masses")
        object.__setattr__(self, "labels", labels)
        object.__setattr__(self, "weights", weights)


@dataclass(frozen=True)
class ClearedOperator:
    """An integer matrix divided by its least common positive denominator."""

    numerator: tuple
    denominator: int

    def verifies(self, kernel):
        if (type(kernel) is not WeightedKernel or type(self.denominator) is not int
                or self.denominator < 1 or type(self.numerator) is not tuple):
            return False
        matrix = kernel.operator
        if len(self.numerator) != len(matrix):
            return False
        common = self.denominator
        for row, expected in zip(self.numerator, matrix):
            if type(row) is not tuple or len(row) != len(expected):
                return False
            for n, value in zip(row, expected):
                if type(n) is not int or n != self.denominator * value:
                    return False
                common = gcd(common, n)
        return common == 1


def _clear(matrix):
    d = lcm(*(q.denominator for row in matrix for q in row))
    return ClearedOperator(tuple(tuple(int(q*d) for q in row) for row in matrix), d)


@dataclass(frozen=True)
class WeightedKernel:
    """Rows index target points, columns source points. Entries exclude masses."""

    source: MeasuredSet
    target: MeasuredSet
    entries: tuple

    def __post_init__(self):
        if type(self.source) is not MeasuredSet or type(self.target) is not MeasuredSet:
            raise ValueError("Expected measured endpoints")
        matrix = exact_matrix(self.entries, len(self.target.labels), len(self.source.labels))
        object.__setattr__(self, "entries", matrix)

    @property
    def operator(self):
        return tuple(tuple(k*w for k, w in zip(row, self.source.weights))
                     for row in self.entries)

    @classmethod
    def identity(cls, space):
        return cls(space, space, tuple(tuple(Fraction(i == j)/w
                                             for j, w in enumerate(space.weights))
                                       for i in range(len(space.labels))))

    def apply(self, values):
        row, = exact_matrix((values,), 1, len(self.source.labels))
        return tuple(sum(a*b for a, b in zip(coeffs, row)) for coeffs in self.operator)

    def then(self, other):
        if type(other) is not WeightedKernel or self.target != other.source:
            raise ValueError("Intermediate measured sets must agree")
        return WeightedKernel(self.source, other.target, matmul(other.operator, self.entries))

    def cleared(self):
        return _clear(self.operator)

    def agreement(self, other):
        """Largest integral source on which the rational outputs agree exactly."""
        if (type(other) is not WeightedKernel or self.source != other.source
                or self.target != other.target):
            raise ValueError("Agreement requires parallel measured endpoints")
        diff = tuple(tuple(a-b for a, b in zip(p, q))
                     for p, q in zip(self.operator, other.operator))
        return integral_kernel(_clear(diff).numerator, len(self.source.labels))

    def integral_source(self, *following):
        """Largest integer source with integer outputs at every supplied step.

        Form each cumulative operator on the original input coordinates. Stack
        its nontrivial congruences, including the final operator's rows.
        """
        cumulative = self
        conditions = set()

        def add_conditions(kernel):
            cert = kernel.cleared()
            for row in cert.numerator:
                g = gcd(cert.denominator, *row)
                modulus = cert.denominator // g
                if modulus > 1:
                    conditions.add((modulus, tuple((n // g) % modulus for n in row)))

        add_conditions(cumulative)
        for step in following:
            cumulative = cumulative.then(step)
            add_conditions(cumulative)
        rank = len(self.source.labels)
        return congruence_kernel(Lattice(self.source.name, identity_matrix(rank)), conditions)


def orbit_example():
    """Compare normalized counting over a fixed point and a free two-point orbit."""
    x = MeasuredSet("points", ("fixed", "left", "right"), (1, 1, 1))
    y = MeasuredSet("orbits", ("fixed orbit", "free orbit"), (Fraction(1, 2), 1))
    z = MeasuredSet("scalar", ("value",), (1,))
    average = WeightedKernel(x, y, ((1, 0, 0), (0, Fraction(1, 2), Fraction(1, 2))))
    integrate = WeightedKernel(y, z, ((1, 1),))
    direct = WeightedKernel(x, z, ((Fraction(1, 2),)*3,))
    return average, integrate, direct


def main():
    average, integrate, direct = orbit_example()
    composite = average.then(integrate)
    print("operator:", composite.cleared())
    print("agreement rank:", composite.agreement(direct).rank)
    print("integral-source index:", composite.integral_source().index)


if __name__ == "__main__":
    main()
