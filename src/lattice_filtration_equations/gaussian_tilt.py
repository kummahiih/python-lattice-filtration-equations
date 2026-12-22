"""XLVIII draft: fixed quadratic and linear Gaussian tilt identities."""

from collections import Counter
from fractions import Fraction as F
from ._rational import native_rational

from category_equations import from_operator
from .semantics import context_equal


def diagonal_witness():
    """Exact slice for A=diag(1,3): transport support at the critical tilt."""
    values = (1, 3)
    a, tau = max(values), sum(values)
    p = q = 2
    theta, x = p + q, F(q*q, 2*a)
    u = F(q, a*theta)
    positive = tuple(1-u*v for v in values)
    exponent = u*tau/(2*(1-u*a)) - u*theta**2/2

    # Structural projection: remove the frozen modes of maximal weight.
    # Those modes are selected by arithmetic; category subtraction
    # computes which coordinate edges remain in the relative frame.
    _, O, C = from_operator(lambda a, b: None)
    all_modes = C()
    extremal = C()
    kept = C()
    for i, v in enumerate(values):
        mode = O * (C(f"e{i+1}") * C(f"q{i+1}")) * O
        all_modes = all_modes + mode
        if v == a:
            extremal = extremal + mode
        else:
            kept = kept + mode
    boundary = all_modes - extremal
    if not context_equal(boundary, kept):
        raise ArithmeticError("Critical support changed the interface")
    incidence = Counter(e.source for e in boundary.operations)
    # Independent arithmetic comparison at the threshold u=1/a.
    arithmetic = {f"e{i+1}" for i, v in enumerate(values) if 1-F(v, a) > 0}
    if set(incidence) != arithmetic:
        raise ArithmeticError("Graph and arithmetic critical support disagree")
    return positive, 1/(positive[0]*positive[1]), exponent, x, tuple(sorted(incidence))


def square_witness(z=(F(3, 2), F(-1, 2))):
    """Check -|z|²+2<z,w> = -|z-w|²+|w|² in dimensionless units."""
    w = (F(1, 2), F(-1, 4))
    if len(z) != 2 or any(type(v) not in (int, F) for v in z):
        raise ValueError("Expected an exact rational plane vector")
    z = tuple(map(native_rational, z))
    norm_w = sum(v*v for v in w)
    original = -sum(v*v for v in z) + 2*sum(v*t for v, t in zip(z, w))
    translated = -sum((v-t)**2 for v, t in zip(z, w)) + norm_w
    sign_control = -sum((v+t)**2 for v, t in zip(z, w)) + norm_w
    return original, translated, sign_control


if __name__ == "__main__":
    print("Quadratic tilt (coefficients, squared determinant, exponent, x, critical support):",
          diagonal_witness())
    print("Linear tilt (original, completed square, wrong shift):", square_witness())
