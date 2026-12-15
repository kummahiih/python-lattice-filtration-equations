"""CLXIV. Minimum-index middle lattice with a prescribed planar line.

The middle step bound is local at one prime. The optimized index is over
all integral sublattices, and may have prime factors away from that place.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from .arithmetic_flag_control import _plane, _primitive, minimum_index
from .chain_gauge import _maximum, _ord
from .dual_examples import determinant, inverse
from .path_lattices import MiddleChoice, _path_bound, rebase_path, shared_middle
from .transformations import Lattice, LatticeMap, matmul, transpose


@dataclass(frozen=True)
class MiddleLine:
    """The inclusion is into the original ambient plane, with its fixed metric."""
    choice: MiddleChoice
    direction: tuple
    generator: tuple
    geometric_minimum: int
    line_precision: int | None
    relative_index: int
    inclusion: LatticeMap
    bound: int | None

    @property
    def index(self):
        return self.choice.lattice.index*self.relative_index


def _pullback(ambient, columns):
    return matmul(transpose(columns), matmul(ambient.gram, columns))


def _generator_in_basis(basis, direction):
    coords = tuple(a for a, in matmul(inverse(basis), transpose((direction,))))
    multiple = lcm(*(x.denominator for x in coords))
    return _primitive(tuple(int(multiple*x) for x in coords))


def _precision(p, choice, v):
    # For every scaled outer product T, evaluate det(v,Tv). Zero imposes
    # no restriction. None means that all the determinants vanish.
    values = []
    for i in choice.active:
        path = choice.paths[i]
        f, g = path.steps
        dets = [v[0]*b-v[1]*a for a, b in zip(*f.operator)]
        outputs = g.apply(v)
        for d in dets:
            for z in outputs:
                minor = Fraction(p)**choice.limit * path.coefficient*d*z
                if minor.denominator % p == 0:
                    raise ArithmeticError("Outer product is not locally integral")
                if minor:
                    values.append(_ord(abs(minor.numerator), p))
    return min(values, default=None)


def _line_inclusion(ambient, basis, plane, v, m):
    """Build the primitive-line candidate and check the induced metric."""
    hnf = hermite_normal_form(Matrix([[v[0], m, 0], [v[1], 0, m]]))
    relative = tuple(tuple(map(int, row)) for row in hnf.tolist())
    columns = matmul(basis, relative)
    chosen = Lattice("controlled middle", _pullback(ambient, columns))
    inclusion = LatticeMap(chosen, ambient, columns)

    # Recheck the index, line containment and strict metric threshold.
    coord = matmul(inverse(relative), transpose((v,)))
    norm = matmul((v,), matmul(plane.gram, transpose((v,))))[0][0]
    if (any(x.denominator != 1 for x, in coord)
            or abs(determinant(columns)) != m*abs(determinant(basis))
            or norm**2 >= chosen.det_squared or not inclusion.is_isometric_embedding):
        raise ArithmeticError("Incorrect metric or line certificate")
    return inclusion


def control_middle_line(prime, ambient, direction, *paths, limit=None):
    """Minimize the total index with a fixed ambient rational direction.

    Use a primitive integer pair for the unoriented line in ambient coordinates.
    The limit convention agrees with shared_middle. The output generator uses
    the coordinates of the greatest compatible lattice.
    """
    _plane(ambient)
    direction = _primitive(direction)
    choice = shared_middle(prime, *paths, limit=limit)
    basis = choice.lattice.columns
    if len(basis) != 2:
        raise ValueError("Expected a plane at the shared node")
    plane = Lattice("compatible middle", _pullback(ambient, basis))
    v = _generator_in_basis(basis, direction)
    n = minimum_index(plane, v)
    precision = _precision(prime, choice, v)
    repair = precision is not None and _ord(n, prime) > precision
    m = n+1 if repair else n
    inclusion = _line_inclusion(ambient, basis, plane, v, m)
    bound = _maximum(_path_bound(prime, rebase_path(x, (inclusion.matrix,))) for x in paths)
    if bound is not None and bound > choice.limit:
        raise ArithmeticError("Chosen lattice exceeds the step limit")
    return MiddleLine(choice, direction, v, n, precision, m, inclusion, bound)


def main():
    from .path_lattices import example
    plane = Lattice("plane", ((9, 0), (0, 4)))
    result = control_middle_line(3, plane, (0, 1), *example())
    print("Largest compatible lattice", result.choice.lattice.columns)
    print("Geometric and constrained relative indices",
          result.geometric_minimum, result.relative_index)
    print("Total index and step bound", result.index, result.bound)
    print("Induced Gram", result.inclusion.source.gram)


if __name__ == "__main__":
    main()
