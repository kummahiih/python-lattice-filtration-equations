"""Fixed flags and supplied forms for the structural weak-duality inequality."""
from dataclasses import dataclass
from fractions import Fraction as F

from .flag_lines import flag_line_witness


@dataclass(frozen=True)
class WeakDualityControl:
    flag_norm_squared: tuple
    first_degree_factor: F
    form_integral: bool
    relative_bound: F
    other_axis_bound: F
    nonintegral_form: bool
    nonintegral_relative_bound: F


def exact_control():
    """Compare fixed supplied forms on the two-dimensional flag example."""
    _, line_norm, degree_factor = flag_line_witness()
    # Tensoring with the determinant axis of squared norm one preserves
    # the two squared norms of the selected basis of the flag lattice.
    metric = (F(1, 4), F(4))
    if line_norm != metric[0] or degree_factor != 1 / line_norm:
        raise ArithmeticError("The fixed flag line no longer has the displayed metric")
    integral_form = (F(1), F(1))
    ratios = tuple(q / m for q, m in zip(integral_form, metric))
    # For any real vector the relative quotient is a weighted mean of
    # these two ratios, so the bound is sharp on the first flag.
    form_integral = all(x.denominator == 1 for x in integral_form)
    nonintegral_form = any(x.denominator != 1 for x in metric)
    # The control form equal to T has relative norm one but fails integrality.
    nonintegral_bound = max(x / m for x, m in zip(metric, metric))
    return WeakDualityControl(metric, degree_factor, form_integral, max(ratios),
                              ratios[1], nonintegral_form, nonintegral_bound)


def main():
    print(exact_control())


if __name__ == "__main__":
    main()
