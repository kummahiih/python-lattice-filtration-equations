"""CXXXIV: exact canonical polygon filters and certified norm-volume bounds."""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from math import prod

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from .dual_examples import determinant, rational_filtration
from .orthogonal_components import OrthogonalComponents
from .transformations import Lattice, LatticeMap


def _positive(value):
    if type(value) not in (int, F):
        raise ValueError("Expected positive exact squared norm bound")
    value = native_fraction(value)
    if value <= 0:
        raise ValueError("Expected positive exact squared norm bound")
    return value


def _budget(source, target, max_entries):
    if type(max_entries) is not int or max_entries < 1:
        raise ValueError("Expected positive entry budget")
    if type(source) is not Lattice or type(target) is not Lattice:
        raise ValueError("Expected typed lattices")
    if max(source.rank, target.rank)**2 > max_entries:
        raise ValueError("Metric or map exceeds entry budget")
    if source.rank > target.rank:
        raise ValueError("Source rank exceeds target rank")


def _polygon_power(target, rank):
    """Return (power, degree) for the positive polygon determinant lower bound."""
    flag = rational_filtration(target.gram)
    for left, right in zip(flag, flag[1:]):
        if rank <= right.rank:
            m = right.rank-left.rank
            d = left.det_squared
            return d**m * (right.det_squared/d)**(rank-left.rank), m
    raise ArithmeticError("Canonical flag does not cover requested rank")


@dataclass(frozen=True)
class SlopeAdmission:
    """A necessary rank-specific condition, not an existence certificate."""

    source: Lattice
    target: Lattice
    norm_squared_bound: F
    minimum_index: int
    max_entries: int
    polygon_power: F
    polygon_degree: int

    @property
    def volume_budget_squared(self):
        return (self.norm_squared_bound**self.source.rank
                * self.source.det_squared/self.minimum_index**2)

    @property
    def possible(self):
        return self.volume_budget_squared**self.polygon_degree >= self.polygon_power

    def verify(self):
        try:
            if (type(self.polygon_degree) is not int
                    or type(self.polygon_power) not in (int, F)):
                return False
            return slope_admission(self.source, self.target, self.norm_squared_bound,
                                   minimum_index=self.minimum_index,
                                   max_entries=self.max_entries) == self
        except (ValueError, TypeError, AttributeError, ArithmeticError, NotImplementedError):
            return False


def slope_admission(source, target, norm_squared_bound, *, minimum_index=1,
                    max_entries=4096):
    """Filter injective maps with the given norm cap and lower saturation index.

    The canonical polygon is obtained from the existing supported rational
    filtration solver. No floating roots or logarithms are evaluated.
    """
    _budget(source, target, max_entries)
    c = _positive(norm_squared_bound)
    if type(minimum_index) is not int or minimum_index < 1:
        raise ValueError("Expected positive integer minimum saturation index")
    p, m = _polygon_power(target, source.rank)
    return SlopeAdmission(source, target, c, minimum_index, max_entries, p, m)


def _psd(a):
    """Exact Schur-complement test for a symmetric rational matrix."""
    a = tuple(tuple(row) for row in a)
    while a:
        pivot = a[0][0]
        if pivot < 0:
            return False
        if not pivot:
            if any(a[0]):
                return False
            a = tuple(row[1:] for row in a[1:])
        else:
            a = tuple(tuple(a[i][j]-a[i][0]*a[0][j]/pivot
                            for j in range(1, len(a)))
                      for i in range(1, len(a)))
    return True


@dataclass(frozen=True)
class InjectionVolumeCertificate:
    admission: SlopeAdmission
    mapping: LatticeMap
    saturation_index: int
    image_det_squared: F
    saturation_det_squared: F

    def verify(self):
        try:
            if (type(self.admission) is not SlopeAdmission
                    or not self.admission.verify()
                    or type(self.saturation_index) is not int
                    or type(self.image_det_squared) not in (int, F)
                    or type(self.saturation_det_squared) not in (int, F)):
                return False
            return certify_injection(
                self.mapping, self.admission.norm_squared_bound,
                minimum_index=self.admission.minimum_index,
                max_entries=self.admission.max_entries) == self
        except (ValueError, TypeError, AttributeError, ArithmeticError, NotImplementedError):
            return False


def certify_injection(mapping, norm_squared_bound, *, minimum_index=1,
                      max_entries=4096):
    """Independently verify injectivity, norm cap and the saturation ledger."""
    if type(mapping) is not LatticeMap:
        raise ValueError("Expected an integral typed map")
    admission = slope_admission(mapping.source, mapping.target, norm_squared_bound,
                                minimum_index=minimum_index, max_entries=max_entries)
    if not admission.possible:
        raise ValueError("Canonical polygon excludes the proposed map")
    # Integer invariant factors determine the index in the saturated image.
    smith = smith_normal_form(Matrix([[int(x) for x in row] for row in mapping.matrix]),
                              domain=ZZ)
    r = mapping.source.rank
    q = prod(abs(int(smith[i, i])) for i in range(r))
    if not q:
        raise ValueError("Map is not injective")
    if q < minimum_index:
        raise ValueError("Actual saturation index is below the requested minimum")
    h = mapping.pullback()
    c = admission.norm_squared_bound
    residual = tuple(tuple(c*g-v for g, v in zip(row_g, row_h))
                     for row_g, row_h in zip(mapping.source.gram, h))
    if not _psd(residual):
        raise ValueError("Map violates squared operator norm cap")
    image = determinant(h)
    saturated = image/q**2
    if (image <= 0 or image > c**r*mapping.source.det_squared
            or saturated**admission.polygon_degree < admission.polygon_power):
        raise ArithmeticError("Norm-volume or canonical polygon ledger failed")
    return InjectionVolumeCertificate(admission, mapping, q, image, saturated)


def certify_component_injection(components, index, entry, *, minimum_index=1,
                                max_entries=4096):
    """Use a verified CXXXIII ordered norm scale on an isometric entry chart."""
    if not isinstance(components, OrthogonalComponents) or not components.verify():
        raise ValueError("Expected verified orthogonal components")
    if type(entry) is not LatticeMap or not entry.is_isometric_embedding:
        raise ValueError("Expected an isometric integral entry")
    mapping = components.restricted_map(index, entry)
    return certify_injection(mapping, components.scales_squared[index],
                             minimum_index=minimum_index, max_entries=max_entries)


def worked_example():
    source = Lattice("S", ((1, 0), (0, 1)))
    target = Lattice("T", ((1, 0, 0), (0, 4, 0), (0, 0, 9)))
    rejected = slope_admission(source, target, 1)
    source2 = Lattice("S2", ((4, 0), (0, 36)))
    mapping = LatticeMap(source2, target, ((2, 0), (0, 3), (0, 0)))
    accepted = certify_injection(mapping, 1, minimum_index=6)
    return rejected, accepted


def main():
    from .orthogonal_components import same_target_example
    a, b = worked_example()
    print("Rank-two unit source admissible:", a.possible)
    print("Saturation index and squared volumes:", b.saturation_index,
          b.image_det_squared, b.saturation_det_squared)
    c, j = same_target_example()
    result = certify_component_injection(c, 0, j)
    print("Component norm bound and verification:",
          result.admission.norm_squared_bound, result.verify())


if __name__ == "__main__":
    main()
