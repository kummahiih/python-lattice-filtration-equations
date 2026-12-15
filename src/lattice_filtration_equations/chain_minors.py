"""CLXVII. From shared signed step bounds to a nonzero minor of a sum.

Matrices act on columns. The prime support for the optimum is computed
from crossed products. Reduced components passed to CX are bounded.
"""
from dataclasses import dataclass, fields, is_dataclass
from fractions import Fraction
from math import prod

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from .all_prime_flags import GlobalMiddle, _content, _rational_gcd, global_middle
from .dual_examples import determinant
from .path_lattices import _scale, rebase_path, shared_middle
from .rational_product_formula import ProductFormulaCertificate, product_formula
from .transformations import exact_matrix, identity_matrix, matmul


def _fixed_scale(paths, basis):
    """Reciprocal of the content of all scaled-by-coefficient outer products."""
    generators = []
    for path in paths:
        f, g = rebase_path(path, (basis,)).steps
        generators.append(path.coefficient * _content(f.operator) * _content(g.operator))
    content = _rational_gcd(generators)
    return 1 / content if content else None


@dataclass(frozen=True)
class ScaleMinimum:
    """No scale means every positive rational is feasible, with no minimum."""
    scale: Fraction | None
    base: GlobalMiddle | None
    # (prime, maximum cycle mean, closed walk in original path indices)
    witnesses: tuple


def optimal_scale(*paths):
    """Least simultaneous scale for full middle sublattices without a flag.

    Feasible scales are exactly positive integer multiples of the answer
    when a cycle exists. An acyclic graph has no least scale.
    """
    # A probe also checks the types and shared measured spaces. Only the
    # existence of a cycle matters here, which is independent of the prime.
    probe = shared_middle(2, *paths)
    if probe.mean is None:
        return ScaleMinimum(None, None, ())
    support = set()
    for i in probe.active:
        g = _scale(paths[i].coefficient, paths[i].steps[1].operator)
        for j in probe.active:
            cross = _content(matmul(g, paths[j].steps[0].operator))
            if cross:
                support.update(p for p, _ in product_formula(cross).valuations)

    scale = Fraction(1)
    witnesses = []
    for p in sorted(support):
        local = probe if p == 2 else shared_middle(p, *paths)
        scale *= Fraction(p) ** local.infimum
        witnesses.append((p, local.mean, tuple(local.active[i] for i in local.walk)))
    base = global_middle(scale, *paths)
    if base.columns is None or _fixed_scale(paths, base.columns) != scale:
        raise ArithmeticError("The simultaneous lattice missed a local optimum")
    return ScaleMinimum(scale, base, tuple(witnesses))


def _same_types(actual, expected):
    """Dataclass equality alone identifies 1, True and 1.0, even in a walk."""
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, tuple):
        return len(actual) == len(expected) and all(_same_types(x, y)
                                                     for x, y in zip(actual, expected))
    if is_dataclass(expected):
        return all(_same_types(getattr(actual, f.name), getattr(expected, f.name))
                   for f in fields(expected))
    return True


def _indices(values, n):
    values = tuple(values)
    if (not values or any(type(i) is not int or not 0 <= i < n for i in values)
            or len(set(values)) != len(values)):
        raise ValueError("Expected distinct in-range indices")
    return values


def _integer(q):
    if q <= 0 or q.denominator != 1:
        raise ArithmeticError("Expected a positive integral factor")
    return q.numerator


@dataclass(frozen=True)
class MinorBound:
    """The five integer factors multiply to |minor| times fixed_scale^order."""
    minimum: ScaleMinimum
    fixed_scale: Fraction
    term_content: Fraction
    sum_content: Fraction
    smith: tuple[int, ...]
    ledger: ProductFormulaCertificate
    factors: tuple[int, int, int, int, int]

    @property
    def order(self):
        return len(self.smith)

    @property
    def normalized(self):
        return self.ledger.real_factor * self.fixed_scale**self.order

    def verifies(self, basis, rows, columns, *paths):
        """Replay the calculation against the proposed paths and coordinates."""
        try:
            if type(self.ledger) is not ProductFormulaCertificate or not self.ledger.verify():
                return False
            expected = minor_bound(basis, rows, columns, *paths)
            return self == expected and _same_types(self, expected)
        except (ValueError, TypeError, ArithmeticError, AttributeError):
            return False


def minor_bound(basis, rows, columns, *paths):
    """Evaluate one ordered, nonempty minor of the sum of two-step paths.

    Pass None for the largest optimal basis, or an integral full basis
    in the original middle coordinates. A zero minor is rejected.
    """
    minimum = optimal_scale(*paths)
    if minimum.scale is None:
        raise ValueError("An acyclic family has no nonzero minor")
    dim = len(minimum.base.columns)
    if basis is None:
        basis = minimum.base.columns
    basis = exact_matrix(basis, dim, dim)
    if any(x.denominator != 1 for row in basis for x in row) or not determinant(basis):
        raise ValueError("Expected a full integral middle basis")
    fixed = _fixed_scale(paths, basis)

    terms = tuple(_scale(path.coefficient, path.steps[0].then(path.steps[1]).operator)
                  for path in paths)
    height, width = len(terms[0]), len(terms[0][0])
    rows = _indices(rows, height)
    columns = _indices(columns, width)
    r = len(rows)
    if len(columns) != r:
        raise ValueError("A minor must be square")
    total = tuple(tuple(sum(term[i][j] for term in terms) for j in range(width))
                  for i in range(height))
    minor = determinant(tuple(tuple(total[i][j] for j in columns) for i in rows))
    if not minor:
        raise ValueError("Product formula requires a nonzero minor")
    ledger = product_formula(minor)
    t = _rational_gcd(_content(term) for term in terms)
    a = _content(total)
    primitive = _scale(1/a, total)
    if any(x.denominator != 1 for row in primitive for x in row):
        raise ArithmeticError("Entry content did not divide the matrix")
    diagonal = smith_normal_form(Matrix([[int(x) for x in row] for row in primitive]),
                                 domain=ZZ)
    smith = tuple(abs(int(diagonal[i, i])) for i in range(r))
    if not all(smith) or smith[0] != 1:
        raise ArithmeticError("Incorrect primitive Smith factors")
    divisor = prod(smith)
    factors = (_integer(fixed/minimum.scale)**r, _integer(minimum.scale*t)**r,
               _integer(a/t)**r, divisor, _integer(abs(minor)/(a**r * divisor)))
    result = MinorBound(minimum, fixed, t, a, smith, ledger, factors)
    if result.normalized != prod(factors):
        raise ArithmeticError("Minor bound does not telescope")
    return result


def five_losses():
    """Each factor is strict. Two routes through separate coordinate blocks."""
    from .chain_gauge import KernelPath
    from .weighted_kernels import MeasuredSet, WeightedKernel

    source = MeasuredSet("input", ("x", "y"), (1, 1))
    middle = MeasuredSet("blocks", ("a", "b", "c", "d"), (1,)*4)
    target = MeasuredSet("output", ("u", "v", "w"), (1, 1, 1))
    a = ((1, 0), (0, 2), (0, 6))
    identity, zero = identity_matrix(2), ((0, 0), (0, 0))
    left = WeightedKernel(source, middle, identity + zero)
    right = WeightedKernel(source, middle, zero + identity)
    first = WeightedKernel(middle, target, tuple(row + tuple(Fraction(x, 27) for x in row)
                                                  for row in a))
    second = WeightedKernel(middle, target, tuple(row + row for row in a))
    return KernelPath(1, (left, first)), KernelPath(2, (right, second))


def main():
    from .all_prime_flags import global_line
    from .simultaneous_flags import ternary_gauss
    data = ternary_gauss()
    for label, basis in [("standard", identity_matrix(2)), ("optimal", None)] + [
            (f"line at {c}", global_line(c, data.base.target, data.direction,
                                         *data.paths).inclusion.matrix) for c in (27, 30, 225)]:
        result = minor_bound(basis, (0, 1), (0, 1), *data.paths)
        print(label, result.fixed_scale, result.ledger.value, result.factors)
    mixed = minor_bound(identity_matrix(4), (0, 2), (0, 1), *five_losses())
    print("Five factors", mixed.factors, mixed.normalized)


if __name__ == "__main__":
    main()
