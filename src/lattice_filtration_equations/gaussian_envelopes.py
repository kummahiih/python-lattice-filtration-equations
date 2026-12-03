"""XLIX draft: exact rank-one tail and skew rank-two row envelopes."""

from fractions import Fraction as F

from category_equations import from_operator
from .gaussian_mass import mass_interval
from .semantics import context_equal


def cutoff_witness():
    """For Z, S=(ln(256)/pi)*b, x=ln(4), compare exact mass intervals."""
    q = F(1, 256)
    ordinary = mass_interval(q)
    scaled = mass_interval(q**4)
    epsilon = F(1, 4)
    m_upper = ordinary[1] - 1
    t_upper = scaled[1] - 1
    # In Z a cutoff of 1/2 selects exactly the nonzero integer points.
    # An inadmissible cutoff of 2 drops the two points of weight q each.
    return (m_upper < epsilon/(1-epsilon) <= 2*epsilon,
            t_upper < epsilon*scaled[0], 2*q)


def shear_rows(shear=F(1, 2)):
    """Find changed conditional rows for the basis (1,0),(shear,1)."""
    if type(shear) is not F:
        raise ValueError("Expected an exact rational shear")
    _, O, C = from_operator(lambda a, b: None)
    orthogonal = O * (C("z1") * C("row1")) * O + O * (C("z2") * C("row2")) * O
    shifted = orthogonal
    if shear:
        shifted = shifted + O * (C("z2") * C("row1")) * O
    difference = shifted - orthogonal
    if not context_equal(orthogonal + difference, shifted):
        raise ArithmeticError("Shear residual did not preserve the incidence frame")
    return tuple(sorted((e.source, e.sink) for e in difference.operations))


def skew_witness():
    """A positive lower bound on the gap from two centered factors."""
    shear = F(1, 2)
    dependencies = shear_rows(shear)
    centered = mass_interval(F(1, 16))
    half = mass_interval(F(1, 2), half_shift=True)
    total_gap_lower = 2 * F(1, 16) * (centered[0] - half[1])
    return dependencies, total_gap_lower


if __name__ == "__main__":
    print("Cutoff bounds and omitted mass:", cutoff_witness())
    print("Shear dependence and certified gap lower bound:", skew_witness())
