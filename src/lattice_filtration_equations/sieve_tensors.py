"""CCXIII. Independent probability roots and products on a common sieve event."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from .discard_roots import meet, seal
from .filter_arrows import FilterNetwork
from .filtration import Stage, canonical_filtration
from .probability_root import ranks, root_filter
from .root_tower import _flag, weighted_tower, window_weights
from .semantics import context_equal
from .tensor_filters import _diagonal, _marked
from .tensor_geometry import tensor_product
from .transformations import Lattice, LatticeMap


@dataclass(frozen=True)
class RootProduct:
    """One draw per factor. Probabilities use two independent copies of that tuple."""

    mass: int
    histories: tuple[int, int]
    lengths: tuple[int, int]
    top_rank: int

    @property
    def probabilities(self):
        return tuple(Fraction(a, self.mass)**2 for a in self.histories)

    @property
    def stages(self):
        return canonical_filtration(_diagonal(self.lengths))

    @property
    def bit(self):
        return self.histories[0] - self.histories[1]


def _combine(pair, a, b):
    even, odd = pair
    return even*a + odd*b, even*b + odd*a


def _factors(rows):
    for cutoff, arrival in rows:
        flag = root_filter(cutoff, [arrival])
        yield flag.mass, tuple(map(len, flag.origins[arrival])), flag.gram


def _contract(factors):
    plain = padded = (1, 0)
    mass = top = 1
    for population, (r, d), _ in factors:
        mass *= population
        plain = _combine(plain, r, d)
        padded = _combine(padded, r+1, d+1)
        if r == d:
            top *= 2
    return RootProduct(mass, plain, padded, top)


def root_product(rows):
    """Contract any nonempty list of (cutoff, arrival) rows without expanding words."""
    rows = tuple(rows)
    if not rows:
        raise ValueError("Select at least one sieve row")
    return _contract(_factors(rows))


@dataclass(frozen=True)
class MarkedProduct:
    report: RootProduct
    inclusion: LatticeMap
    network: FilterNetwork

    def tied_neighbors(self):
        """One R-to-D flip per factor. A present arrow means that factor tied."""
        f = self.network.frame
        k = len(f.labels[0])
        last = "R" * k
        neighbors = tuple(last[:i] + "D" + last[i+1:] for i in range(k))
        mask = seal(f, f.C(last)*f.C(*neighbors))
        return meet(mask, self.network.term)

    @property
    def bits(self):
        """Decode every factor from the marked graph alone, in input order."""
        edges = self.network.frame.state(self.tied_neighbors()).edges
        tied = {v.index("D") for _, v in edges}
        return tuple(int(i not in tied) for i in range(len(self.network.frame.labels[0])))

    @property
    def bit(self):
        return int(context_equal(self.tied_neighbors(), self.network.frame.C()))


def marked_product(rows, *, max_axes=32):
    """Materialize the status tensor and its two parity sums for small examples."""
    rows = tuple(rows)
    if not rows or type(max_axes) is not int or max_axes < 2 or 2**len(rows) > max_axes:
        raise ValueError("Expected a nonempty tensor within the axis budget")
    factors = tuple(_factors(rows))
    report = _contract(factors)
    tensor = tensor_product(*(Lattice(f"row {i}", g)
                              for i, (_, _, g) in enumerate(factors)))
    words = tuple(map("".join, product("RD", repeat=len(rows))))
    metric = tensor.materialize(max_entries=max_axes**2)
    diagonal = tuple(metric.gram[i][i].numerator for i in range(len(words)))
    net = _marked(_diagonal(diagonal), words)
    matrix = tuple((0, 1) if w.count("D") % 2 else (1, 0) for w in words)
    parity = Lattice("deletion parity", _diagonal(report.lengths))
    inclusion = LatticeMap(parity, metric, matrix)
    if not inclusion.is_isometric_embedding:
        raise ArithmeticError("Parity sums disagree with the tensor Gram")
    return MarkedProduct(report, inclusion, net)


def _mean(values):
    """Mean over a full dyadic period, not the empirical sieve window."""
    acc = 0
    for z in values[:-1]:
        acc = 2*acc + z
    return Fraction(acc + values[-1], 2**(len(values)-1))


@dataclass(frozen=True)
class PeriodTest:
    rows: tuple[Fraction, ...]
    columns: tuple[Fraction, ...]
    joint: Fraction

    @property
    def slices_pass(self):
        return all(q.denominator == 1 for q in self.rows + self.columns)

    @property
    def member(self):
        return self.slices_pass and self.joint.denominator == 1


def period_test(table):
    """Membership for the full tensor of two independent dyadic jump lattices."""
    table = tuple(tuple(row) for row in table)
    if (len(table) < 2 or len(table[0]) < 2 or any(len(row) != len(table[0]) for row in table)
            or any(type(z) is not int for row in table for z in row)):
        raise ValueError("Expected an integer table with at least two rows and columns")
    rows = tuple(map(_mean, table))
    return PeriodTest(rows, tuple(map(_mean, zip(*table))), _mean(rows))


@dataclass(frozen=True)
class SharedJumps:
    """Image in class coordinates with the original single-event metric."""

    weights: tuple[int, ...]
    free: int
    inclusion: LatticeMap
    stages: tuple[Stage, ...]

    @property
    def index(self):
        return 2**(len(self.weights)-1-self.free)

    def contains(self, values):
        values = tuple(values)
        if len(values) != len(self.weights) or any(type(x) is not int for x in values):
            raise ValueError("Expected one integer per valuation class")
        return _mean(values[self.free:]).denominator == 1


def shared_jumps(X, T, depths):
    """Pointwise products on the same event, for at least two positive depths.

    Only the largest two depths affect the answer. The first coordinates
    are free and the remaining lattice is a shorter CXCV tower.
    """
    depths = tuple(depths)
    if len(depths) < 2 or any(type(d) is not int or d < 1 for d in depths):
        raise ValueError("Expected at least two positive integer depths")
    largest, second = sorted(depths, reverse=True)[:2]
    w = window_weights(X, T, largest)
    b = second - 1
    tail = weighted_tower(w[b:])
    n = len(w)
    matrix = tuple(tuple(int(i == j) if i < b or j < b
                         else tail.inclusion.matrix[i-b][j-b]
                         for j in range(n)) for i in range(n))
    gram = tuple(tuple((w[i] if i == j else 0) if i < b or j < b
                       else tail.inclusion.source.gram[i-b][j-b]
                       for j in range(n)) for i in range(n))
    inclusion = LatticeMap(Lattice("shared event", gram),
                           Lattice("valuation classes", _diagonal(w)), matrix)
    if not inclusion.is_isometric_embedding:
        raise ArithmeticError("Incorrect shared-event metric")

    # The largest quotient scale of the tail cannot exceed its total
    # weight. Every preceding class weighs at least the entire tail.
    blocks = []
    for stage in tail.stages[1:]:
        vectors = tuple((0,)*b + v for v in stage.basis[-stage.quotient_rank:])
        blocks.append((vectors, stage.quotient_det_squared))
    for j in reversed(range(b)):
        axis = tuple(int(i == j) for i in range(n))
        blocks.append(((axis,), Fraction(w[j])))
    return SharedJumps(w, b, inclusion, _flag(blocks))


def main():
    for rows in (((15, 3), (15, 5)), ((12, 3), (15, 5)), ((35, 5), (17, 5), (8, 5))):
        example = marked_product(rows)
        report = example.report
        print(rows, "histories", report.histories, "parity Gram", report.lengths,
              "last rank gain", report.top_rank, "bit", example.bit)
    for cutoff in (115, 135):
        view = marked_product((cutoff >> j, 5) for j in range(5))
        recovered = sum(bit << j for j, bit in enumerate(view.bits))
        print("Cutoff", cutoff, "bits", view.bits, "recovered length", recovered)
    for z in (4, 8):
        result = period_test(((0, 0), (0, 0), (0, z)))
        print("Double reset", z, "slices", result.slices_pass,
              "joint mean", result.joint, "member", result.member)
    for depths in ((3, 1), (3, 2), (3, 3), (3, 3, 2, 1)):
        image = shared_jumps(24, 8, depths)
        print(depths, "free classes", image.free, "index", image.index,
              "ranks", ranks(image.stages))


if __name__ == "__main__":
    main()
