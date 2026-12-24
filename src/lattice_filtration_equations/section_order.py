"""DSP II. Compile a section order for one observation horizon."""
from collections.abc import Sequence
from math import prod

from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form

from .filter_equations import Scalar, exact


def horizon_order(poles: Sequence[Scalar], n: int) -> tuple[int, ...] | None:
    """First lexicographic order preserving every externally integral word.

    The returned indices refer to the original poles, including repetitions.
    None means no permutation works at this horizon. The search visits at
    most 2**len(poles) subsets, intended for small factorization problems.
    """
    values = tuple(map(exact, poles))
    if not values or any(not 0 < a < 1 for a in values):
        raise ValueError("expected a nonempty list of RC poles")
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive horizon")
    gains = tuple(a.denominator-a.numerator for a in values)

    def column(mask: int) -> list[int]:
        # First column of C_prefix H_suffix, truncated at the record length.
        v = [1] + [0]*(n-1)
        for i, a in enumerate(values):
            if mask & (1 << i):
                v = [gains[i]*x for x in v]
            else:
                v = [a.denominator*x - a.numerator*y for x, y in zip(v, [0]+v)]
        return v

    h = column(0)
    total = Matrix(n, n, lambda i, j: h[i-j] if i >= j else 0)
    coordinates = hermite_normal_form(total.row_join(prod(gains)*eye(n))).inv()

    # Each prefix subset has the same possible continuations on every visit.
    # DFS exhausts an earlier visit before another ordering reaches that subset.
    seen = set()
    indices = range(len(values))
    stack = [(0, iter(indices))]
    path = []
    while stack:
        mask, choices = stack[-1]
        for i in choices:
            child = mask | (1 << i)
            if child == mask or child in seen:
                continue
            seen.add(child)
            if not all(x.is_Integer for x in coordinates * Matrix(column(child))):
                continue
            path.append(i)
            if len(path) == len(values):
                return tuple(path)
            stack.append((child, iter(indices)))
            break
        else:
            stack.pop()
            if path:
                path.pop()
    return None
