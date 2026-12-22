"""XXXVIII: exact rank-two to rank-one witnesses for Lemma 10.6."""

from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_fraction, native_rational

from .degree_laws import degree_certificate
from .dual_examples import inverse
from .semantics import context_equal
from .transformations import Lattice, LatticeMap, TransformationDiagram, prefix_quotient


@dataclass(frozen=True)
class VanishingExample:
    quotient_sq: Fraction | None
    norm_sq: Fraction
    fake_norm_sq: Fraction
    image_sq: Fraction | None
    index: int | None
    map_zero: bool
    real_bound: bool
    target_strict: bool
    target_equal: bool
    graph_edges: tuple


def _factor_edges(q, a, i, f):
    """Compress the three factors, verify graph edges and all actual paths."""
    maps = (q, a, i, q.then(a), a.then(i), f)
    d = TransformationDiagram(maps)
    C, I, O = d.C, d.I, d.O
    compact = O * (((C("M") * (C("Q") + I)) * (C("J") + I)) * C("N")) * O
    explicit = O * ((C("M") * C("Q", "J", "N")) +
                    (C("Q") * C("J", "N")) + (C("J") * C("N"))) * O
    if not d.verify_rewrite(compact, explicit):
        raise ArithmeticError("Image factorization does not commute")
    return tuple(sorted((e.source, e.sink) for e in compact.operations))


def worked_example(multiplier=1, target_sq=4, cap_sq=None, shear=1):
    """Use t=0, target length² >0, and cap_sq = exp(2c) when supplied."""
    if type(multiplier) is not int or type(shear) is not int:
        raise ValueError("Expected integer multiplier and shear")
    if type(target_sq) not in (int, Fraction) or target_sq <= 0:
        raise ValueError("Expected a positive exact target squared length")
    b = native_fraction(target_sq)
    src = Lattice("M", ((1, shear), (shear, 1 + shear**2)))
    dst = Lattice("N", ((b,),))
    f = LatticeMap(src, dst, ((0, multiplier),))
    true_norm = b * multiplier**2 * inverse(src.gram)[1][1]
    cap = true_norm if cap_sq is None and true_norm else (1 if cap_sq is None else cap_sq)
    cap = native_rational(cap)
    if type(cap) not in (int, Fraction) or cap <= 0:
        raise ValueError("Expected a positive exact squared cap")
    # Omitting the Schur complement would use the lower diagonal entry.
    fake_norm = b * multiplier**2 / src.gram[1][1]
    if not multiplier:
        # The zero map has no positive-rank image slope. In particular
        # do not take a log of its zero norm just to evaluate a premise.
        return VanishingExample(None, true_norm, fake_norm, None, None,
                                True, True, b > cap, b == cap, ())

    q = prefix_quotient(src, 1, "Q").map
    img = Lattice("J", ((b*multiplier**2,),))
    a = LatticeMap(q.target, img, ((1,),))
    i = LatticeMap(img, dst, ((multiplier,),))
    edges = _factor_edges(q, a, i, f)
    cert = degree_certificate(f, ((1, 0), (0, 1)), 1, cap)
    if (cert.quotient_sq != q.target.det_squared or
            cert.image_sq != img.det_squared or not i.is_isometric_embedding or
            cert.operator_bound != (true_norm <= cap) or cert.index != abs(multiplier) or
            true_norm != img.det_squared/q.target.det_squared):
        raise ArithmeticError("Exact norm, metric, index or saturation check failed")
    return VanishingExample(cert.quotient_sq, true_norm, fake_norm, cert.image_sq,
                            cert.index, False, cert.operator_bound, b > cap,
                            b == cap, edges)


def main():
    for m, cap in ((1, 4), (2, 16), (1, 2), (0, 1)):
        c = worked_example(m, cap_sq=cap)
        print(f"m={m}, cap²={cap}: norm²={c.norm_sq}, index={c.index}, "
              f"bound={c.real_bound}, strict target={c.target_strict}, "
              f"target equality={c.target_equal}, zero={c.map_zero}")


if __name__ == "__main__":
    main()
