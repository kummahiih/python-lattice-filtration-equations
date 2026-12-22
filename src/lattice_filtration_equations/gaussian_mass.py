"""XLVII: exact rank-one Gaussian mass intervals with graph residuals."""

from collections import Counter
from fractions import Fraction as F
from ._rational import native_rational

from category_equations import from_operator
from .semantics import context_equal


def shell_counts(count, half_shift=False, duplicate_origin=False):
    """Recover the retained multiplicities from the frozen membership edges."""
    if type(count) is not int or count < 1:
        raise ValueError("Expected at least one retained shell")
    if type(half_shift) is not bool or type(duplicate_origin) is not bool:
        raise ValueError("Expected Boolean shell convention flags")
    if half_shift and duplicate_origin:
        raise ValueError("The half-shift has no origin to duplicate")
    _, O, C = from_operator(lambda a, b: None)
    shells = tuple(f"shell:{i}" for i in range(count))

    def freeze(term):
        return O * term * O

    skeleton = freeze(C("root") * C(*shells))
    memberships = C()
    # Doubled point coordinates make both cosets integral.
    for i, shell in enumerate(shells):
        v = 2*i + int(half_shift)
        points = (v, -v) if v else (0,)
        names = [f"point:{p}" for p in points]
        if duplicate_origin and not v:
            names.append("point:0-copy")
        memberships = memberships + freeze(C(shell) * C(*names))

    remaining = (skeleton + memberships) - skeleton
    if not context_equal(remaining, memberships):
        raise ArithmeticError("Residual does not retain exactly the membership stars")
    cardinalities = Counter(edge.source for edge in remaining.operations)
    return tuple(cardinalities[shell] for shell in shells)


def mass_interval(base, count=3, half_shift=False):
    """Closed rational enclosure; base is q (center) or q^(1/4) (half shift)."""
    base = native_rational(base)
    if type(base) is not F or not 0 < base < 1:
        raise ValueError("Expected a rational base strictly between zero and one")
    factors = shell_counts(count, half_shift)

    def power(i):
        return (2*i+1)**2 if half_shift else i*i

    partial = sum(m * base**power(i) for i, m in enumerate(factors))
    first = 2 * base**power(count)
    ratio = base**(power(count+1) - power(count))
    return partial, partial + first / (1 - ratio)


def comparisons():
    """Strict comparisons of full masses and one finite double-count control."""
    narrow = mass_interval(F(1, 16))
    shifted = mass_interval(F(1, 2), half_shift=True)
    broad = mass_interval(F(1, 2))
    broken = sum(m * F(1, 16)**(i*i)
                 for i, m in enumerate(shell_counts(3, duplicate_origin=True)))
    return (shifted[1] < narrow[0], narrow[1] < broad[0],
            broad[1]/2 < narrow[0], narrow[1] < broken)


if __name__ == "__main__":
    print("Shift, raw width, normalized width, double-count control:", comparisons())
