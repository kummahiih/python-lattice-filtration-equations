"""CLXVI. Simultaneous bounds at all rational primes via rational contents.

A positive rational scale c encodes the signed step limits v_p(c).
A failed bound and an impossible canonical line are distinct outcomes.
"""

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_fraction, native_rational
from math import gcd, isqrt, lcm

from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form

from .arithmetic_flag_control import _plane, _primitive, minimum_index
from .chain_gauge import KernelPath
from .dual_examples import determinant
from .one_prime_flags import _generator_in_basis, _line_inclusion, _pullback
from .path_lattices import _scale, rebase_path
from .transformations import Lattice, LatticeMap, matmul


def _rational_gcd(values):
    numerator, denominator = 0, 1
    for value in values:
        numerator = gcd(numerator, value.numerator)
        denominator = lcm(denominator, value.denominator)
    return Fraction(numerator, denominator)


def _content(matrix):
    return _rational_gcd(x for row in matrix for x in row)


def _guard_basis(rows, dimension):
    """Integer basis dual to the lattice spanned by coordinate and guard rows."""
    if not rows:
        return tuple(tuple(int(i == j) for j in range(dimension)) for i in range(dimension))
    common = lcm(*(x.denominator for row in rows for x in row))
    integral = Matrix([[int(common*x) for x in row] for row in rows])
    dual = hermite_normal_form(Matrix.hstack(common*eye(dimension), integral.T))
    raw = common*dual.inv().T
    if not all(x.is_Integer for x in raw):
        raise ArithmeticError("Nonintegral dual basis")
    hnf = hermite_normal_form(Matrix([[int(x) for x in row] for row in raw.tolist()]))
    if not all(x.is_Integer for x in Matrix(rows)*hnf):
        raise ArithmeticError("A guard failed on the computed basis")
    return tuple(tuple(map(int, row)) for row in hnf.tolist())


def _check_bound(paths, columns, scale):
    for path in paths:
        f, g = rebase_path(path, (columns,)).steps
        value = scale*path.coefficient*_content(f.operator)*_content(g.operator)
        if value.denominator != 1:
            raise ArithmeticError("Step bound fails at a denominator prime")


@dataclass(frozen=True)
class GlobalMiddle:
    """A missing basis means a failed final relaxation, recorded in history."""
    scale: Fraction
    active: tuple
    history: tuple
    columns: tuple | None

    @property
    def index(self):
        return None if self.columns is None else int(abs(determinant(self.columns)))


def global_middle(scale, *paths):
    """Greatest compatible sublattice of the standard middle lattice at every prime."""
    scale = native_rational(scale)
    if type(scale) not in (int, Fraction) or scale <= 0:
        raise ValueError("Expected a positive rational scale")
    scale = native_fraction(scale)
    if not paths or any(type(x) is not KernelPath or len(x.steps) != 2 for x in paths):
        raise ValueError("Expected two-step paths")
    f, g = paths[0].steps
    if any(x.steps[0].source != f.source or x.steps[0].target != f.target
           or x.steps[1].target != g.target for x in paths):
        raise ValueError("Paths must share their three measured sets")

    active, entries, exits = [], [], []
    for i, path in enumerate(paths):
        first, last = path.steps
        if path.coefficient and _content(first.operator) and _content(last.operator):
            active.append(i)
            entries.append(first.operator)
            exits.append(_scale(scale*path.coefficient, last.operator))
    arcs = tuple(tuple(_content(matmul(h, f)) for f in entries) for h in exits)
    values = tuple(map(_content, entries))
    history = [values]
    # At p, negative valuations are longest adjusted walk values. Zero
    # arc contents encode absent arcs. The last round tests feasibility.
    for _ in active:
        updated = tuple(_rational_gcd((floor, *(x*row[j] for x, row in zip(values, arcs))))
                        for j, floor in enumerate(values))
        history.append(updated)
        if updated == values:
            break
        values = updated
    else:
        if active:
            return GlobalMiddle(scale, tuple(active), tuple(history), None)

    rows = [row for d, h in zip(values, exits) for row in _scale(d, h)]
    columns = _guard_basis(rows, len(f.target.labels))
    _check_bound(paths, columns, scale)
    return GlobalMiddle(scale, tuple(active), tuple(history), columns)


def _divisor_ceiling(g, n, max_trials):
    if g == 0 or g % n == 0:
        return n
    if g < n:
        return None
    # The first divisor at least n is either small, or paired with the
    # largest small divisor encountered. Test both sides of each pair.
    best = g
    for d in range(1, isqrt(g)+1):
        if d > max_trials:
            raise ValueError("Divisor search budget exceeded")
        if g % d == 0:
            if d >= n:
                return d
            if g//d >= n:
                best = g//d
            else:
                return best
    return best


@dataclass(frozen=True)
class GlobalLine:
    base: GlobalMiddle
    generator: tuple | None
    geometric_minimum: int | None
    obstruction_gcd: int | None
    relative_index: int | None
    inclusion: LatticeMap | None

    @property
    def index(self):
        return None if self.inclusion is None else self.base.index*self.relative_index


def global_line(scale, ambient, direction, *paths, max_trials=100000):
    """Find a minimum or prove infeasibility for a fixed rational line in a plane.

    An absent base indicates infeasible step bounds. With a base, a missing
    inclusion means the positive obstruction gcd is below the strict geometric
    threshold. Search budget exhaustion raises and never certifies failure.
    """
    _plane(ambient)
    direction = _primitive(direction)
    if type(max_trials) is not int or max_trials < 1:
        raise ValueError("Expected a positive divisor budget")
    base = global_middle(scale, *paths)
    if len(paths[0].steps[0].target.labels) != 2:
        raise ValueError("Expected a middle plane")
    basis = base.columns
    if basis is None:
        return GlobalLine(base, None, None, None, None, None)

    plane = Lattice("all-prime middle", _pullback(ambient, basis))
    v = _generator_in_basis(basis, direction)
    n = minimum_index(plane, v)
    g = 0
    for i in base.active:
        f, h = rebase_path(paths[i], (basis,)).steps
        outputs = h.apply(v)
        for a, b in zip(*f.operator):
            area = v[0]*b-v[1]*a
            for z in outputs:
                minor = base.scale*paths[i].coefficient*area*z
                if minor.denominator != 1:
                    raise ArithmeticError("Nonintegral transverse determinant")
                g = gcd(g, minor.numerator)
    m = _divisor_ceiling(g, n, max_trials)
    if m is None:
        return GlobalLine(base, v, n, g, None, None)
    inclusion = _line_inclusion(ambient, basis, plane, v, m)
    _check_bound(paths, inclusion.matrix, base.scale)
    return GlobalLine(base, v, n, g, m, inclusion)


def main():
    from .simultaneous_flags import ternary_gauss
    data = ternary_gauss()
    for c in (1, 3, 33):
        result = global_line(c, data.base.target, data.direction, *data.paths)
        print("Scale, base index, threshold, gcd, total index",
              c, result.base.index, result.geometric_minimum, result.obstruction_gcd,
              result.index)


if __name__ == "__main__":
    main()
