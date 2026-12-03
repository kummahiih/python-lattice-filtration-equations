"""Exact fixed module-lattice example for the structural part of Proposition 11.8."""
from dataclasses import dataclass
from fractions import Fraction

from .transformations import Lattice, LatticeMap, TransformationDiagram, prefix_quotient


def _diagonal(*entries):
    return tuple(tuple(value if i == j else 0 for j in range(len(entries)))
                 for i, value in enumerate(entries))


@dataclass(frozen=True)
class IntersectionExample:
    kernel_module_rank: int
    kernel_det_squared: Fraction
    source_det_squared: Fraction
    quotient_det_squared: Fraction
    image_det_squared: Fraction
    target_det_squared: Fraction
    image_index: int
    squared_norm_ratio: Fraction
    category_routes: bool
    wrong_routes: bool
    composed: bool
    wrong_composite: bool


def exact_example(*, zero_kernel=False):
    """Use one fixed R=Z[i] example with j=1, or its j=0 subexample."""
    x = Lattice("X", _diagonal(1, 1, 1, 1, 1, 1))
    first = () if zero_kernel else (1, 1)
    f = Lattice("F", _diagonal(*first, 5, 5))
    # Select only the last two source columns to restrict to j=0.
    full = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
            (0, 0, 0, 1), (0, 0, 2, 0), (0, 0, 0, 2))
    inc = LatticeMap(f, x, tuple(row[-f.rank:] for row in full))
    p = prefix_quotient(x, 4, "P")
    # At zero kernel the source itself is the metric quotient.
    quotient = (LatticeMap.identity(f) if zero_kernel
                else prefix_quotient(f, 2, "F/D").map)
    kernel_det_squared = Fraction(1)  # zero lattice or unit coefficient plane
    image = Lattice("I", _diagonal(4, 4))
    factor = LatticeMap(quotient.target, image, ((1, 0), (0, 1)))
    inclusion = LatticeMap(image, p.map.target, ((2, 0), (0, 2)))
    wrong = LatticeMap(image, p.map.target, ((3, 0), (0, 3)))
    projected = inc.then(p.map)
    if inc.pullback() != f.gram or factor.pullback() != _diagonal(4, 4):
        raise ArithmeticError("The fixed example lost its supplied metrics")
    arrows = (factor, inclusion) if zero_kernel else (quotient, factor, inclusion)
    skeleton = TransformationDiagram(arrows)
    labels = [arrows[0].source.name] + [edge.target.name for edge in arrows]
    # The support shortcut receives a matrix only after typed path composition.
    closure = tuple(skeleton.path(*labels[i:j + 1])
                    for i in range(len(labels)) for j in range(i + 1, len(labels)))
    diagram = TransformationDiagram(closure)
    wrong_direct = quotient.then(factor).then(wrong)
    bad_diagram = TransformationDiagram(
        wrong_direct if (arrow.source, arrow.target) == (f, p.map.target) else arrow
        for arrow in closure
    )

    def check_routes(d):
        C, I, O = d.C, d.I, d.O
        compact = C(labels[0])
        for middle in labels[1:-1]:
            compact = compact * (C(middle) + I)
        compact = O * (compact * C(labels[-1])) * O
        explicit = C()
        for i, source in enumerate(labels):
            for target in labels[i + 1:]:
                explicit = explicit + O * (C(source) * C(target)) * O
        return d.verify_rewrite(compact, explicit)

    category_routes, wrong_routes = check_routes(diagram), check_routes(bad_diagram)
    image_index = 4
    if image.det_squared != image_index**2 * p.map.target.det_squared:
        raise ArithmeticError("Image index ledger does not match the fixed inclusion")
    if f.det_squared != kernel_det_squared * quotient.target.det_squared:
        raise ArithmeticError("Additivity ledger does not match the fixed quotient")
    return IntersectionExample(
        len(first) // 2, kernel_det_squared, f.det_squared, quotient.target.det_squared,
        image.det_squared, p.map.target.det_squared, image_index, Fraction(4, 5), category_routes, wrong_routes,
        projected == quotient.then(factor).then(inclusion),
        projected == quotient.then(factor).then(wrong),
    )


def main():
    print("Nonzero kernel:", exact_example())
    print("Zero kernel:", exact_example(zero_kernel=True))


if __name__ == "__main__":
    main()
