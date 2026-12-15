"""CLXXI. Split rational joint actions on the largest integral projector domain.

Label lists may include systems absent on this space. We check that the
actual joint eigenspaces span before interpreting interpolation as projection.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm, prod

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from .advanced_examples import matmul
from .chain_minors import _same_types
from .chain_volumes import _pullback, _scale
from .dual_examples import determinant
from .saturated_agreement import integral_kernel
from .transformations import Lattice, LatticeMap, exact_matrix, identity_matrix


def _shift(matrix, value):
    return tuple(tuple(x - value if i == j else x for j, x in enumerate(row))
                 for i, row in enumerate(matrix))


def _projection(operators, labels, q):
    out = identity_matrix(len(operators[0]))
    for t in labels:
        if t != q:
            j = next(i for i, (a, b) in enumerate(zip(q, t)) if a != b)
            factor = _scale(1 / (q[j]-t[j]), _shift(operators[j], t[j]))
            out = matmul(out, factor)
    return out


def _eigenbasis(operators, q):
    rows = []
    for a, value in zip(operators, q):
        for row in _shift(a, value):
            denom = lcm(*(x.denominator for x in row))
            rows.append(tuple(int(denom*x) for x in row))
    return integral_kernel(rows, len(operators[0])).columns


@dataclass(frozen=True)
class JointBlock:
    label: tuple[F, ...]
    projection: tuple
    basis: tuple

    @property
    def multiplicity(self):
        return len(self.basis[0])


def _columns(blocks):
    return tuple(tuple(x for block in blocks for x in block.basis[i])
                 for i in range(len(blocks[0].basis)))


@dataclass(frozen=True)
class JointSplitting:
    blocks: tuple[JointBlock, ...]
    smith: tuple[int, ...]

    @property
    def columns(self):
        """Concatenate the saturated eigenbases in the supplied label order."""
        return _columns(self.blocks)

    @property
    def index(self):
        return prod(self.smith)

    @property
    def exponent(self):
        return self.smith[-1]

    def contains(self, vector):
        x = tuple(vector)
        if len(x) != len(self.smith) or any(type(a) is not int for a in x):
            raise ValueError("Expected integer input coordinates")
        return all(sum(a*b for a, b in zip(row, x)).denominator == 1
                   for block in self.blocks for row in block.projection)

    def inclusion(self, ambient, name="split"):
        """Include the domain with the induced metric, even for oblique blocks."""
        if type(ambient) is not Lattice or ambient.rank != len(self.smith):
            raise ValueError("Expected a lattice of the joint action's rank")
        s = self.columns
        return LatticeMap(Lattice(name, _pullback(ambient.gram, s)), ambient, s)

    def restricted_projections(self, ambient, name="split"):
        """Integral arrows from the common domain to the original lattice."""
        j = self.inclusion(ambient, name)
        return tuple(LatticeMap(j.source, ambient, matmul(b.projection, j.matrix))
                     for b in self.blocks)

    def verifies(self, operators, labels):
        try:
            expected = joint_splitting(operators, labels)
            return _same_types(self, expected) and self == expected
        except (ValueError, TypeError, ArithmeticError, AttributeError, IndexError):
            return False


def joint_splitting(operators, labels):
    """Check a simultaneous rational splitting and measure its integral defect.

    Input matrices act on coefficient columns. Labels are tuples in the
    same operator order. A full joint eigenbasis implies commutativity.
    """
    operators = tuple(tuple(map(tuple, a)) for a in operators)
    if not operators or not operators[0]:
        raise ValueError("Expected operators in positive dimension")
    n = len(operators[0])
    operators = tuple(exact_matrix(a, n, n) for a in operators)
    labels = tuple(labels)
    labels = exact_matrix(labels, len(labels), len(operators))
    if not labels or len(set(labels)) != len(labels):
        raise ValueError("Supply a nonempty list of distinct joint labels")

    bases = tuple(_eigenbasis(operators, q) for q in labels)
    if sum(len(b[0]) for b in bases) != n:
        raise ValueError("The indicated rational joint eigenspaces do not span")
    blocks = tuple(JointBlock(q, _projection(operators, labels, q), basis)
                   for q, basis in zip(labels, bases))
    s = _columns(blocks)
    det = abs(determinant(s))
    if not det:
        raise ArithmeticError("Dependent joint eigenbases")
    # Check every column against the independently solved kernel blocks.
    start = 0
    for b in blocks:
        stop = start + b.multiplicity
        expected = tuple(tuple(x if start <= j < stop else 0
                               for j, x in enumerate(row)) for row in s)
        if (matmul(b.projection, s) != expected or
                sum(b.projection[i][i] for i in range(n)) != b.multiplicity):
            raise ArithmeticError("Projector action or trace mismatch")
        start = stop
    diagonal = smith_normal_form(Matrix(s), domain=ZZ)
    result = JointSplitting(blocks, tuple(abs(int(diagonal[i, i])) for i in range(n)))
    denominator = lcm(*(x.denominator for b in blocks for row in b.projection for x in row))
    if result.index != det or result.exponent != denominator:
        raise ArithmeticError("Smith data disagree with volume or denominators")
    return result


def main():
    for name, a in (("swap", ((0, 1), (1, 0))), ("sign", ((1, 0), (0, -1)))):
        split = joint_splitting((a,), ((1,), (-1,)))
        print(name, "multiplicities", tuple(b.multiplicity for b in split.blocks),
              "index", split.index, "exponent", split.exponent)


if __name__ == "__main__":
    main()
