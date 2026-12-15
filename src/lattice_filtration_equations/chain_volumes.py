"""CLXIX. Squared volumes of weighted paths on their successive images."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm, prod

from .advanced_examples import matmul, transpose
from .chain_gauge import KernelPath
from .chain_minors import _same_types
from .dual_examples import determinant, inverse
from .saturated_agreement import integral_kernel
from .transformations import Lattice, exact_matrix, identity_matrix
from .weighted_kernels import MeasuredSet, WeightedKernel


def _scale(s, matrix):
    return tuple(tuple(s*x for x in row) for row in matrix)


def _pullback(gram, columns):
    return matmul(transpose(columns), matmul(gram, columns))


@dataclass(frozen=True)
class MetricPath:
    """Metrics follow the measured nodes in order, in their label coordinates.

    The optional full-column-rank frame specifies the starting subspace.
    Point masses are already included in the operators. A path coefficient
    multiplies the last arrow, including in its ambient volume.
    """
    path: KernelPath
    metrics: tuple[Lattice, ...]
    frame: tuple | None = None

    def __post_init__(self):
        if type(self.path) is not KernelPath:
            raise ValueError("Expected a weighted kernel path")
        steps = self.path.steps
        spaces = (steps[0].source,) + tuple(step.target for step in steps)
        metrics = tuple(self.metrics)
        if len(metrics) != len(spaces) or any(
                type(g) is not Lattice or g.rank != len(space.labels)
                for g, space in zip(metrics, spaces)):
            raise ValueError("Supply a metric of the correct rank at every node")
        n = metrics[0].rank
        frame = identity_matrix(n) if self.frame is None else tuple(map(tuple, self.frame))
        if not frame or not 1 <= len(frame[0]) <= n:
            raise ValueError("Expected one to source-rank columns")
        frame = exact_matrix(frame, n, len(frame[0]))
        if not determinant(_pullback(metrics[0].gram, frame)):
            raise ValueError("Initial columns must be independent")
        object.__setattr__(self, "metrics", metrics)
        object.__setattr__(self, "frame", frame)


@dataclass(frozen=True)
class ImageStage:
    columns: tuple
    gram: tuple
    saturated_basis: tuple
    content: F | None
    primitive_gram_det: F

    @property
    def rank(self):
        return len(self.saturated_basis[0])

    @property
    def gram_det(self):
        return determinant(self.gram)


def _stage(metric, columns):
    # The annihilator and its annihilator use the coordinate pairing.
    # A nonstandard metric matters only when measuring the two lattices.
    n, d = len(columns), len(columns[0])
    denominator = lcm(*(x.denominator for row in columns for x in row))
    annihilator = integral_kernel(transpose(_scale(denominator, columns)), n)
    chart = integral_kernel(transpose(annihilator.columns), n)
    basis = chart.columns
    primitive = determinant(_pullback(metric.gram, basis)) if chart.rank else F(1)
    gram = _pullback(metric.gram, columns)
    content = None
    if chart.rank == d:
        coordinates = matmul(inverse(chart.basis)[:d], columns)
        if matmul(basis, coordinates) != columns:
            raise ArithmeticError("Image outside its saturated lattice span")
        content = abs(determinant(coordinates))
        if not content or content**2 * primitive != determinant(gram):
            raise ArithmeticError("Incorrect primitive determinant")
    elif determinant(gram) != 0:
        raise ArithmeticError("Rank and Gram determinant disagree")
    return ImageStage(columns, gram, basis, content, primitive)


@dataclass(frozen=True)
class ChainVolume:
    stages: tuple[ImageStage, ...]
    ambient: tuple[F, ...]
    restricted: tuple[F | None, ...]
    gram_operator: tuple

    @property
    def dimension(self):
        return len(self.gram_operator)

    @property
    def volume_squared(self):
        return determinant(self.gram_operator)

    def verifies(self, data):
        """Replay against the original kernels, metrics and frame."""
        try:
            expected = chain_volume(data)
            return _same_types(self, expected) and self == expected
        except (ValueError, TypeError, ArithmeticError, AttributeError):
            return False


def chain_volume(data):
    """Report a zero at first rank loss and no d-volume ratios thereafter."""
    if type(data) is not MetricPath:
        raise ValueError("Expected a path with metrics")
    steps = data.path.steps
    d = len(data.frame[0])
    stages = [_stage(data.metrics[0], data.frame)]
    ambient, restricted = [], []
    ordered = identity_matrix(d)
    for i, step in enumerate(steps, 1):
        a = step.operator
        if i == len(steps):
            a = _scale(data.path.coefficient, a)
        before = stages[-1]
        metric = data.metrics[i]
        after = _stage(metric, matmul(a, before.columns))
        stages.append(after)
        ambient.append(determinant(_pullback(metric.gram, a)) / data.metrics[i-1].det_squared)
        if before.rank < d:
            restricted.append(None)
            continue
        change = matmul(inverse(before.gram), after.gram)
        ordered = matmul(ordered, change)
        ratio = determinant(change)
        if ratio * before.gram_det != after.gram_det:
            raise ArithmeticError("Incorrect restricted volume")
        restricted.append(ratio)

    operator = matmul(inverse(stages[0].gram), stages[-1].gram)
    if stages[-1].rank == d and ordered != operator:
        raise ArithmeticError("Ordered product of metric changes failed")
    if prod(x for x in restricted if x is not None) != determinant(operator):
        raise ArithmeticError("Incorrect total squared volume")
    return ChainVolume(tuple(stages), tuple(ambient), tuple(restricted), operator)


def two_point(frame=None):
    """Take the mean and signed contrast, then retain only the mean."""
    points = MeasuredSet("points", ("left", "right"), (F(1, 2), F(1, 2)))
    modes = MeasuredSet("modes", ("mean", "contrast"), (1, 1))
    mean = MeasuredSet("mean", ("mean",), (1,))
    transform = WeightedKernel(points, modes, ((1, 1), (1, -1)))
    project = WeightedKernel(modes, mean, ((1, 0),))
    metrics = tuple(Lattice(x.name, identity_matrix(len(x.labels))) for x in (points, modes, mean))
    return MetricPath(KernelPath(1, (transform, project)), metrics, frame)


def main():
    for label, frame in (("constant", ((1,), (1,))), ("contrast", ((1,), (-1,))),
                         ("plane", None)):
        result = chain_volume(two_point(frame))
        print(label, "ranks", tuple(s.rank for s in result.stages),
              "factors", result.restricted, "total", result.volume_squared)


if __name__ == "__main__":
    main()
