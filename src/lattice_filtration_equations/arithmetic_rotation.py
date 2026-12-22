"""CXVII: rational rotations, geometric terms and arithmetic level kernels."""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from math import gcd, lcm

from sympy import Rational, atan2

from .advanced_examples import matmul, transpose
from .degree_laws import index_identity
from .dual_examples import determinant
from .geometry import geometric_from_operator, geometric_lattice, t
from .index_covolume import finite_index_covolume
from .level_geometry import LevelStructure
from .rational_product_formula import MAX_COMPONENT, product_formula
from .rational_twists import FiniteRationalTwists, RationalTwist
from .transformations import Lattice, LatticeMap, identity_matrix


def _rotation(cosine, sine):
    if any(type(x) not in (int, F) for x in (cosine, sine)):
        raise ValueError("Expected exact rational cosine and sine")
    c, s = native_fraction(cosine), native_fraction(sine)
    if c*c+s*s != 1:
        raise ValueError("Expected a unit rational rotation")
    d = lcm(c.denominator, s.denominator)
    if d > MAX_COMPONENT:
        raise ValueError("Rotation denominator exceeds CX bound")
    a, b = int(c*d), int(s*d)
    if gcd(a, d) != 1:
        raise ArithmeticError("Reduced rational rotation must have a unit numerator")
    k = (pow(a, -1, d)*b) % d if d > 1 else 0
    return ((c, -s), (s, c)), ((d, k), (0, 1)), d


def _data(cosine, sine):
    rotation, kernel, d = _rotation(cosine, sine)
    square = Lattice("I", identity_matrix(2))
    model = FiniteRationalTwists((
        RationalTwist(square, identity_matrix(2)),
        RationalTwist(Lattice("T", square.gram), rotation),
    ))
    level = LevelStructure(square, kernel)
    common = level.kernel_lattice(name="K")
    image = matmul(rotation, level.kernel)
    if any(x.denominator != 1 for row in image for x in row):
        raise ArithmeticError("Rotation kernel image must be integral")
    target_level = LevelStructure(square, tuple(tuple(int(x) for x in row) for row in image))
    left = LatticeMap(common, square, level.kernel)
    right = LatticeMap(common, model.twists[1].metric, image)
    if (level.order != d or target_level.order != d
            or not left.is_isometric_embedding or not right.is_isometric_embedding
            or index_identity(left)[0] != d or index_identity(right)[0] != d):
        raise ArithmeticError("Coincidence indices or metrics failed")
    ledger = product_formula(d)
    schedule = tuple((p, ("I", "T"), "T", level.kernel) for p, _ in ledger.valuations)
    budget = finite_index_covolume(model, identity_matrix(2), schedule)
    if budget.index_factor != d or budget.volume_factor != 1:
        raise ArithmeticError("Rotation prime budget failed")
    return model, level, target_level, left, right, budget


@dataclass(frozen=True)
class ArithmeticRotation:
    cosine: F
    sine: F
    model: FiniteRationalTwists
    source_level: LevelStructure
    image_level: LevelStructure
    source_inclusion: LatticeMap
    image_inclusion: LatticeMap
    budget: object

    @property
    def index(self):
        return self.source_level.order

    def geometric_terms(self):
        """Use the original geometric turn; verify exact generator coordinates."""
        _, _, C = geometric_from_operator(2)
        original = C((1, 0))*C((0, 1))
        angle = atan2(Rational(self.sine.numerator, self.sine.denominator),
                      Rational(self.cosine.numerator, self.cosine.denominator))
        rotated = t(original, angle)
        a, b = geometric_lattice(original), geometric_lattice(rotated)
        expected = {tuple(Rational(x.numerator, x.denominator) for x in v)
                    for v in transpose(self.model.twists[1].matrix)}
        if (set(tuple(v) for v in b.basis) != expected
                or a.determinant != 1 or b.determinant != 1):
            raise ArithmeticError("Geometric turn differs from rational rotation")
        return original, rotated

    def verify(self):
        try:
            expected = _data(self.cosine, self.sine)
            return ((self.model, self.source_level, self.image_level,
                     self.source_inclusion, self.image_inclusion, self.budget) == expected
                    and self.budget.verify()
                    and self.model.twists[1].volume_squared == 1
                    and self.source_inclusion.source.det_squared == self.index**2)
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def arithmetic_rotation(cosine=F(3, 5), sine=F(4, 5)):
    """Minimal coincidence kernel for a reduced rational planar rotation."""
    data = _data(cosine, sine)
    return ArithmeticRotation(native_fraction(cosine), native_fraction(sine), *data)


def main():
    c = arithmetic_rotation()
    c.geometric_terms()
    print("source kernel:", c.source_level.kernel)
    print("image kernel:", c.image_level.kernel)
    print("index:", c.index, "labels:", tuple(c.source_level.representatives()))
    print("Gram volume factor:", c.model.twists[1].volume_squared)
    print("prime budget:", c.budget.index_factor, "verified:", c.verify())


if __name__ == "__main__":
    main()
