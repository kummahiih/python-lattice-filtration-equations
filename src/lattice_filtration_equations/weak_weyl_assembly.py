"""Exact equal-target Gram–Schmidt slice for the weak Weyl filtration."""
from fractions import Fraction


def _dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def _project_off(row, direction):
    coefficient = Fraction(_dot(row, direction), _dot(direction, direction))
    return tuple(a - coefficient * b for a, b in zip(row, direction))


def assembly_control():
    """The order distinguishes preserving a test from merely being orthogonal."""
    lower, upper = (1, 1), (1, 2)
    lower_test, upper_test = (1, 0), (-1, 1)
    residual = _project_off(upper, lower)
    reversed_upper = upper  # reversing leaves the uncorrected upper row first
    reversed_lower = _project_off(lower, upper)
    return {
        "triangular_tests": (
            (_dot(lower, lower_test), _dot(lower, upper_test)),
            (_dot(upper, lower_test), _dot(upper, upper_test)),
        ),
        "upper_residual": residual,
        "upper_test_preserved": _dot(residual, upper_test) == _dot(upper, upper_test),
        "cross_zero": _dot(residual, lower) == 0,
        "norms_squared": (_dot(upper, upper), _dot(residual, residual)),
        "agrees_on_later_kernel": _dot(residual, upper_test) == _dot(upper, upper_test),
        "agrees_off_later_kernel": _dot(residual, lower_test) == _dot(upper, lower_test),
        "reversed_cross_zero": _dot(reversed_upper, reversed_lower) == 0,
        "reversed_lower_test_at_upper": _dot(reversed_lower, upper_test),
    }


def main():
    print(assembly_control())


if __name__ == "__main__":
    main()
