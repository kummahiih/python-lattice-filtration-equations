"""Canonical filtrations of ideal and reported crystal translation cells."""
from fractions import Fraction as F
from sympy import pi, Rational
from .geometry import geometric_from_operator, generator_vectors, t, s
from .crystal_examples import examples
from .crystal_filtration import canonical_crystal_filtration, canonical_period_filtration


def cell_periods(a,c,angle):
    """Construct two planar and one axial period using the geometric operations."""
    _,_,C = geometric_from_operator(3)
    e = C((1,0,0))
    def vector(term):
        return generator_vectors(term)[0]
    return (vector(s(e,a)),vector(s(t(e,angle),a)),
            vector(s(t(e,pi/2,plane=(1,3)),c)))


def examples_filtration():
    # Nominal experimental decimals; see doc/crystal-filtration.md.
    cscl,_ = examples()
    return (
        ("CsCl (unit cell)",canonical_crystal_filtration(cscl)),
        ("rutile (nominal)",canonical_period_filtration(cell_periods(F(45942,10000),F(29587,10000),pi/2))),
        ("graphite (nominal)",canonical_period_filtration(cell_periods(F(24617,10000),F(67106,10000),pi/3))),
    )


def main():
    for name,Flt in examples_filtration():
        print(name, "canonical ranks:",Flt.vertices,
              "reciprocal ranks:",Flt.reciprocal().vertices)
        for stage in Flt.stages[1:]:
            print(" rank",stage.rank,"basis:",Flt.stage_periods(Flt.vertices.index(stage.rank)),
                  "quotient determinant:",stage.quotient_det_squared)
    for c in (F(9,10),F(19,20),F(1),F(2)):
        report=canonical_period_filtration(cell_periods(1,c,pi/3))
        print("hexagonal c/a =",c, "canonical ranks:",report.vertices)


if __name__ == "__main__":
    main()
