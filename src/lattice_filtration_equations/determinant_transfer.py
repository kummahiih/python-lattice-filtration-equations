"""CLXX. Compare rational Gram operators by traces and an ordered product.

The comparison operators and the scalars are supplied data. Nothing here
constructs a Rallis operator, a space of automorphic forms or a theta lift.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction, native_rational
from math import prod

from .advanced_examples import matmul
from .auxiliary_heights import SignedHeight, signed_height
from .chain_gauge import KernelPath
from .chain_minors import _same_types
from .chain_volumes import MetricPath, _scale, chain_volume
from .dual_examples import determinant
from .transformations import Lattice, exact_matrix, identity_matrix
from .weighted_kernels import MeasuredSet, WeightedKernel


def _positive(x):
    if type(x) not in (int, F):
        raise ValueError("Expected a positive rational scalar")
    x = native_fraction(x)
    if x <= 0:
        raise ValueError("Expected a positive rational scalar")
    return x


@dataclass(frozen=True)
class TraceData:
    traces: tuple[F, ...]
    coefficients: tuple[F, ...]

    @property
    def det(self):
        return (-1)**len(self.traces) * self.coefficients[-1]

    def multiplicity(self, root):
        """Algebraic multiplicity of a supplied rational eigenvalue."""
        if type(root) not in (int, F):
            raise ValueError("Expected a rational root candidate")
        root = native_rational(root)
        coeffs = self.coefficients
        count = 0
        while len(coeffs) > 1:
            quotient = [coeffs[0]]
            for a in coeffs[1:]:
                quotient.append(a + root * quotient[-1])
            if quotient.pop():
                break
            count += 1
            coeffs = quotient
        return count


def trace_data(matrix):
    """Traces of powers 1 through d and descending coefficients of det(tI-A)."""
    matrix = tuple(map(tuple, matrix))
    d = len(matrix)
    if not d:
        raise ValueError("Expected a positive matrix dimension")
    matrix = exact_matrix(matrix, d, d)
    power = identity_matrix(d)
    traces, coefficients = [], [F(1)]
    for k in range(1, d+1):
        power = matmul(power, matrix)
        traces.append(sum(power[i][i] for i in range(d)))
        coefficients.append(-sum(coefficients[k-i] * traces[i-1]
                                 for i in range(1, k+1)) / k)
    result = TraceData(tuple(traces), tuple(coefficients))
    if result.det != determinant(matrix):
        raise ArithmeticError("Trace recurrence disagrees with elimination")
    return result


@dataclass(frozen=True)
class Single:
    """One comparison map, its Gram scalar and the operator on common coordinates."""
    data: MetricPath
    scalar: F
    transported: tuple

    def __post_init__(self):
        if type(self.data) is not MetricPath or len(self.data.path.steps) != 1:
            raise ValueError("Expected a single comparison map")
        d = len(self.data.frame[0])
        object.__setattr__(self, "scalar", _positive(self.scalar))
        object.__setattr__(self, "transported", exact_matrix(self.transported, d, d))


@dataclass(frozen=True)
class Comparison:
    chain: MetricPath
    scalar: F
    singles: tuple[Single, ...]

    def __post_init__(self):
        if type(self.chain) is not MetricPath:
            raise ValueError("Expected a chain with metrics")
        d = len(self.chain.frame[0])
        singles = tuple(self.singles)
        if len(singles) != len(self.chain.path.steps) or any(
                type(x) is not Single or len(x.transported) != d for x in singles):
            raise ValueError("Need one comparison of the common dimension per step")
        object.__setattr__(self, "scalar", _positive(self.scalar))
        object.__setattr__(self, "singles", singles)


@dataclass(frozen=True)
class Transfer:
    chain_operator: tuple
    matched: tuple[TraceData, ...]
    single_volumes: tuple[F, ...]
    scalar_ratio: F

    @property
    def dimension(self):
        return len(self.chain_operator)

    @property
    def volume_squared(self):
        return determinant(self.chain_operator)

    @property
    def predicted(self):
        return self.scalar_ratio**self.dimension * prod(self.single_volumes)

    def verifies(self, data):
        try:
            expected = transfer(data)
            return _same_types(self, expected) and self == expected
        except (ValueError, TypeError, ArithmeticError, AttributeError):
            return False


def transfer(data):
    """Check the trace comparisons and the stronger, ordered Gram identity."""
    if type(data) is not Comparison:
        raise ValueError("Expected a comparison")
    chain = chain_volume(data.chain)
    if not chain.volume_squared:
        raise ValueError("Chain must be injective on the selected span")
    product = identity_matrix(chain.dimension)
    matched, volumes = [], []
    for single in data.singles:
        result = chain_volume(single.data)
        if not result.volume_squared:
            raise ValueError("Single map must be injective on its selected span")
        normalized = _scale(1 / single.scalar, result.gram_operator)
        evidence = trace_data(normalized)
        if evidence != trace_data(single.transported):
            raise ValueError("Traces of powers disagree")
        matched.append(evidence)
        volumes.append(result.volume_squared)
        product = matmul(product, single.transported)
    if chain.gram_operator != _scale(data.scalar, product):
        raise ValueError("Ordered product does not give the chain Gram operator")
    ratio = data.scalar / prod(s.scalar for s in data.singles)
    certificate = Transfer(chain.gram_operator, tuple(matched), tuple(volumes), ratio)
    if certificate.predicted != certificate.volume_squared:
        raise ArithmeticError("Transferred determinant mismatch")
    return certificate


@dataclass(frozen=True)
class RatioHeights:
    dimension: int
    chain: SignedHeight
    scalar: SignedHeight
    singles: tuple[SignedHeight, ...]

    @property
    def factored(self):
        return self.scalar.minimum**self.dimension * prod(s.minimum for s in self.singles)

    @property
    def separate_unit_cost(self):
        """Budget with multiplier one on every factor before multiplication."""
        return self.scalar.cost(1)**self.dimension * prod(s.cost(1) for s in self.singles)

    def verifies(self, reference, choices):
        try:
            expected = ratio_heights(reference, choices)
            return _same_types(self, expected) and self == expected
        except (ValueError, TypeError, ArithmeticError, AttributeError):
            return False


def ratio_heights(reference, choices):
    """Reference divided by the chosen comparison at p, with tail one."""
    base = transfer(reference)
    results = tuple((p, transfer(data)) for p, data in choices)
    if any((r.dimension, len(r.matched)) != (base.dimension, len(base.matched))
           for _, r in results):
        raise ValueError("All comparisons must have the same dimension and length")

    def height(value):
        return signed_height(1, ((p, value(base) / value(r)) for p, r in results))

    chain = height(lambda r: r.volume_squared)
    scalar = height(lambda r: r.scalar_ratio)
    singles = tuple(height(lambda r: r.single_volumes[j]) for j in range(len(base.matched)))
    report = RatioHeights(base.dimension, chain, scalar, singles)
    if report.factored != chain.minimum or chain.cost(1) > report.separate_unit_cost:
        raise ArithmeticError("Height factorization failed")
    return report


def example(u=1, v=1, scale=1):
    """Compare two rectangular chain steps with two separate square maps."""
    u, v, scale = map(_positive, (u, v, scale))
    plane = MeasuredSet("plane", ("x", "y"), (1, 1))
    space = MeasuredSet("space", ("x", "y", "z"), (1, 1, 1))
    g = Lattice("plane", identity_matrix(2))
    h = Lattice("space", identity_matrix(3))
    first = WeightedKernel(plane, space, ((2*u, 0), (0, 1), (0, 0)))
    second = WeightedKernel(space, space, ((1, 0, 0), (0, 3*v, 0), (0, 0, 7)))
    chain = MetricPath(KernelPath(scale, (first, second)), (g, h, h))

    def swapped(x, y):
        step = WeightedKernel(plane, plane, ((y, 0), (0, x)))
        data = MetricPath(KernelPath(1, (step,)), (g, g))
        return Single(data, 1, ((x*x, 0), (0, y*y)))

    return Comparison(chain, scale**2, (swapped(2*u, 1), swapped(1, 3*v)))


def main():
    report = transfer(example(scale=2))
    print("Singles", report.single_volumes, "Gram scalar", report.scalar_ratio,
          "chain", report.volume_squared)
    choices = ((2, example(u=F(1, 2), scale=2)), (3, example(v=3, scale=F(1, 3))))
    heights = ratio_heights(example(), choices)
    print("Separate unit budgets, combined unit budget, signed optimum",
          heights.separate_unit_cost, heights.chain.cost(1), heights.factored)


if __name__ == "__main__":
    main()
