"""CLXII. Sharp coordinate gauges for sums of finite rational kernel chains.

Exponents are signed. None denotes minus infinity, the exponent of zero.
The three input lattices are local at one specified rational prime.
"""

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_fraction
from math import gcd, isqrt, lcm, prod

from sympy import Matrix, ZZ, diag
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp

from .weighted_kernels import MeasuredSet, WeightedKernel


@dataclass(frozen=True)
class KernelPath:
    """One exact coefficient and a nonempty sequence in application order."""
    coefficient: Fraction
    steps: tuple

    def __post_init__(self):
        if type(self.coefficient) not in (int, Fraction):
            raise ValueError("Expected an exact rational coefficient")
        steps = tuple(self.steps)
        if not steps or any(type(step) is not WeightedKernel for step in steps):
            raise ValueError("Expected a nonempty path of weighted kernels")
        if any(a.target != b.source for a, b in zip(steps, steps[1:])):
            raise ValueError("Kernel path has incompatible intermediate spaces")
        object.__setattr__(self, "steps", steps)
        object.__setattr__(self, "coefficient", native_fraction(self.coefficient))


@dataclass(frozen=True)
class LocalInputs:
    """Column Hermite basis in input coordinates and ascending Smith factors."""
    columns: tuple
    smith: tuple

    @property
    def index(self):
        return prod(self.smith)

    @property
    def denominator(self):
        return self.smith[-1]


@dataclass(frozen=True)
class ChainGauge:
    prime: int
    combined: WeightedKernel
    step_bounds: tuple
    path_exponents: tuple
    exponent: int | None
    step_residue: tuple
    path_residue: tuple
    prefixes: LocalInputs
    individual: LocalInputs
    final: LocalInputs

    @property
    def step_bound(self):
        return _maximum(self.step_bounds)

    @property
    def path_bound(self):
        return _maximum(self.path_exponents)


def _maximum(exponents):
    return max((e for e in exponents if e is not None), default=None)


def _ord(n, p):
    if n == 0:
        raise ValueError("Zero has no finite order")
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def _exponent(matrix, p):
    return max((_ord(a.denominator, p)-_ord(a.numerator, p)
                for row in matrix for a in row if a), default=None)


def _reduce(matrix, exponent, p):
    factor = Fraction(p)**exponent

    def residue(a):
        x = factor*a
        if x.denominator % p == 0:
            raise ArithmeticError("Bound does not clear the local denominator")
        return (x.numerator * pow(x.denominator, -1, p)) % p
    return tuple(tuple(residue(a) for a in row) for row in matrix)


def _product_mod(left, right, p):
    cols = tuple(zip(*right))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) % p for col in cols)
                 for row in left)


def _sum(matrices, rows, cols, p=None):
    total = [[0]*cols for _ in range(rows)]
    for matrix in matrices:
        for i, row in enumerate(matrix):
            for j, a in enumerate(row):
                total[i][j] += a
    return tuple(tuple(a % p if p else a for a in row) for row in total)


def _check_bound(matrix, bound, residue, p):
    if bound is None:
        if any(a for row in matrix for a in row):
            raise ArithmeticError("Nonzero operator at zero bound")
    elif _reduce(matrix, bound, p) != residue:
        raise ArithmeticError("Leading matrix disagrees with the exact sum")


def _local_inputs(guards, h, p):
    rows = [row for matrix in guards for row in matrix]
    unit = (1,)*h
    common = lcm(*(x.denominator for row in rows for x in row))
    modulus = p**_ord(common, p)
    if modulus == 1:
        return LocalInputs(tuple(tuple(int(i == j) for j in range(h)) for i in range(h)), unit)

    # Replace each rational row by a congruence. Only the p-part of the
    # common denominator belongs in the modulus.
    integral = Matrix([[int(common*x) % modulus for x in row] for row in rows])
    diagonal, left, right = smith_normal_decomp(integral, domain=ZZ)
    if (left*integral*right != diagonal or abs(left.det()) != 1
            or abs(right.det()) != 1 or not diagonal.is_diagonal()):
        raise ArithmeticError("Invalid integral Smith basis change")
    steps = [modulus//gcd(modulus, int(diagonal[i, i])) if i < diagonal.rows else 1
             for i in range(h)]
    basis = hermite_normal_form(right*diag(*steps))
    if abs(basis.det()) != prod(steps):
        raise ArithmeticError("Incorrect local index")
    if any(x.q % p == 0 for x in Matrix(rows)*basis):
        raise ArithmeticError("Basis does not clear every local guard")
    return LocalInputs(tuple(tuple(map(int, row)) for row in basis.tolist()),
                       tuple(sorted(steps)))


def _prime(p):
    if type(p) is not int or p < 2 or any(p % j == 0 for j in range(2, isqrt(p)+1)):
        raise ValueError("Expected a prime")
    return p


def chain_gauge(prime, *paths):
    """Compare step estimates, completed terms and their weighted sum.

    Prefix guards include every unweighted partial composition of a path
    in the support and also its weighted endpoint. Zero coefficients impose
    no conditions. All measured endpoints must agree, even for zero terms.
    """
    p = _prime(prime)
    if not paths or any(type(path) is not KernelPath for path in paths):
        raise ValueError("Expected at least one typed kernel path")
    src, dst = paths[0].steps[0].source, paths[0].steps[-1].target
    if any(path.steps[0].source != src or path.steps[-1].target != dst for path in paths):
        raise ValueError("Paths must have common measured endpoints")
    rows, cols = len(dst.labels), len(src.labels)
    terms, prefixes, bounds, exponents, leads = [], [], [], [], []
    for path in paths:
        c = path.coefficient
        if not c:
            bounds.append(None)
            exponents.append(None)
            continue
        cumulative = None
        bound = _exponent(((c,),), p)
        unit = _reduce(((c,),), bound, p)[0][0]
        leading = tuple(tuple(unit if i == j else 0 for j in range(cols))
                        for i in range(cols))
        for step in path.steps:
            matrix = step.operator
            e = _exponent(matrix, p)
            if bound is not None and e is not None:
                bound += e
                leading = _product_mod(_reduce(matrix, e, p), leading, p)
            else:
                bound = None
            cumulative = step if cumulative is None else cumulative.then(step)
            prefixes.append(cumulative.operator)
        term = WeightedKernel(src, dst, tuple(tuple(c*x for x in row)
                                              for row in cumulative.entries))
        terms.append(term)
        e = _exponent(term.operator, p)
        exponents.append(e)
        bounds.append(bound)
        if bound is not None:
            leads.append((bound, leading))
        _check_bound(term.operator, bound, leading, p)

    # Summation uses kernel entries. The gauge calculation always uses
    # the operator, including the source masses exactly once.
    combined = WeightedKernel(src, dst, _sum((t.entries for t in terms), rows, cols))
    op = combined.operator
    exponent = _exponent(op, p)
    big, small = _maximum(bounds), _maximum(exponents)
    step_residue = _sum((m for d, m in leads if d == big), rows, cols, p)
    term_matrices = [term.operator for term in terms]
    path_residue = _sum((_reduce(m, small, p) for m in term_matrices
                         if small is not None and _exponent(m, p) == small), rows, cols, p)
    _check_bound(op, big, step_residue, p)
    _check_bound(op, small, path_residue, p)

    final = _local_inputs([op], cols, p)
    individual = _local_inputs(term_matrices, cols, p)
    all_steps = _local_inputs(prefixes + term_matrices, cols, p)
    for lower, upper in ((all_steps, individual), (individual, final)):
        if not all(x.is_Integer for x in Matrix(upper.columns).inv()*Matrix(lower.columns)):
            raise ArithmeticError("Incorrect local lattice containment")
    return ChainGauge(p, combined, tuple(bounds), tuple(exponents), exponent,
                      step_residue, path_residue, all_steps, individual, final)


def example(prime=3, depth=2):
    """A two-coordinate example with arbitrary losses at both comparisons."""
    if type(depth) is not int or depth < 1:
        raise ValueError("Expected positive depth")
    n = _prime(prime)**depth
    source = MeasuredSet("input", ("x", "y"), (1, 1))
    middle = MeasuredSet("middle", ("u", "v"), (1, 1))
    target = MeasuredSet("output", ("z",), (1,))
    first = WeightedKernel(source, middle, ((Fraction(1, n*n), 0),
                                            (Fraction(-1, n*n), Fraction(1, n))))
    second = WeightedKernel(middle, target, ((1, 1),))
    other = WeightedKernel(source, target, ((1, Fraction(-1, n)),))
    return KernelPath(1, (first, second)), KernelPath(1, (other,))


def main():
    result = chain_gauge(3, *example())
    print("Step, path, final exponents", result.step_bound, result.path_bound, result.exponent)
    print("Final operator", result.combined.operator)
    for level in (result.prefixes, result.individual, result.final):
        print("Input basis and index", level.columns, level.index)


if __name__ == "__main__":
    main()
