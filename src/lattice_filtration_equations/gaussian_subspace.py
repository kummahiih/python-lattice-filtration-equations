"""L draft: proper-subspace bounds on a fixed diagonal lattice."""

from fractions import Fraction as F

from category_equations import from_operator
from .gaussian_mass import mass_interval
from .semantics import context_equal
from .transformations import Lattice, LatticeMap


def deformation_witness():
    """Compare support, pullback on the tangent, and the dual normal scale."""
    base = Lattice("Z²", ((1, 0), (0, 1)))
    axis = Lattice("E∩Z²", ((1,),))
    identity = ((1, 0), (0, 1))

    _, O, C = from_operator(lambda a, b: None)
    column = [O * (C(f"e{i}") * C(f"metric:{i}")) * O for i in (0, 1)]
    full = column[0] + column[1]
    tangent = full - column[1]
    if not context_equal(tangent, column[0]):
        raise ArithmeticError("Normal removal changed the tangent boundary")
    axes = {e.source for e in tangent.operations}
    basis = tuple((int(f"e{i}" in axes),) for i in (0, 1))

    def observe(normal):
        stretch = Lattice(f"normal squared={normal}", ((1, 0), (0, normal)))
        ambient = LatticeMap(base, stretch, identity)
        restricted = LatticeMap(axis, base, basis).then(ambient)
        return (restricted.is_isometric_embedding, ambient.is_isometric_isomorphism,
                stretch.det_squared, stretch.dual().gram[1][1])

    return tuple(sorted(axes)), observe(4), observe(2)


def mass_comparisons():
    """Certify the event < stretch ratio < soft ratio < 3/4."""
    q = F(3, 4)
    broad = mass_interval(q, 6)
    soft = mass_interval(q**2, 6)
    stretch = mass_interval(q**4, 6)
    return 1 < stretch[0], stretch[1] < soft[0], soft[1]/broad[0] < F(3, 4)


if __name__ == "__main__":
    print("Graph tangent and two metric checks:", deformation_witness())
    print("Exact subspace and deformed mass comparisons:", mass_comparisons())
