"""CXII: relative height of diagonal commensurable rational lattices.

Rank one and two only. Intersection geometry is derived from coprimality;
typed maps certify inclusions, and CX certifies the prime index ledgers.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction

from .degree_laws import index_identity
from .rational_height import multiplicative_height
from .rational_product_formula import (
    MAX_COMPONENT, ProductFormulaCertificate, product_formula,
)
from .transformations import Lattice, LatticeMap, TransformationDiagram


def _scales(values):
    values = tuple(values)
    if len(values) not in (1, 2):
        raise ValueError("Expected one or two rational scales")
    if any(type(q) not in (int, F) or not q for q in values):
        raise ValueError("Expected nonzero exact rational scales")
    return tuple(native_fraction(q) for q in values)


def _diag(values):
    return tuple(tuple(v if i == j else 0 for j in range(len(values)))
                 for i, v in enumerate(values))


def _inclusions(scales):
    a = tuple(abs(q.numerator) for q in scales)
    b = tuple(q.denominator for q in scales)
    n = len(scales)
    left = Lattice("L", _diag((1,) * n))
    right = Lattice("M", _diag(tuple(q*q for q in scales)))
    common = Lattice("K", _diag(tuple(x*x for x in a)))
    # Positive generator bases: signs of rational scales do not change lattices.
    return (LatticeMap(common, left, _diag(a)),
            LatticeMap(common, right, _diag(b)))


@dataclass(frozen=True)
class RelativeHeightCertificate:
    scales: tuple[F, ...]
    left: LatticeMap
    right: LatticeMap
    left_ledger: ProductFormulaCertificate
    right_ledger: ProductFormulaCertificate

    @property
    def indices(self):
        return int(self.left_ledger.value), int(self.right_ledger.value)

    @property
    def height(self):
        return max(self.indices)

    @property
    def squared_covolumes(self):
        return (self.left.target.det_squared, self.right.target.det_squared,
                self.left.source.det_squared)

    def diagram(self):
        """Return the typed intersection fork, not a graph-only proof."""
        d = TransformationDiagram((self.left, self.right))
        return d, d.C("K") * d.C("L", "M")

    def verify(self):
        try:
            if (type(self.scales) is not tuple
                    or type(self.left) is not LatticeMap
                    or type(self.right) is not LatticeMap):
                return False
            q = _scales(self.scales)
            if (self.left, self.right) != _inclusions(q):
                return False
            if any(type(c) is not ProductFormulaCertificate or not c.verify()
                   for c in (self.left_ledger, self.right_ledger)):
                return False
            for m, c in ((self.left, self.left_ledger), (self.right, self.right_ledger)):
                index, image, target = index_identity(m)
                if (not m.is_isometric_embedding or c.value != index
                        or image != m.source.det_squared
                        or image != index**2 * target):
                    return False
            # The diagonal intersection proof is in the chapter. Here
            # verify its exact metric and typed inclusion data.
            if q.count(q[0]) == len(q):
                if self.height != multiplicative_height(q[0])**len(q):
                    return False
            d, term = self.diagram()
            return (d.check_term(term) and term.sinks == {"K"}
                    and term.sources == {"L", "M"}
                    and {(e.source, e.sink) for e in term.operations}
                    == {("K", "L"), ("K", "M")})
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def relative_height(scales):
    """Certificate for L=Z^n, M=diag(scales)Z^n, n=1 or 2.

    Each inclusion index must be within CX's bounded factorization domain.
    The input is diagonal; no general intersection search is claimed.
    """
    q = _scales(scales)
    a, b = 1, 1
    for x in q:
        a *= abs(x.numerator)
        b *= x.denominator
    if max(a, b) > MAX_COMPONENT:
        raise ValueError("Inclusion index exceeds CX toy bound")
    left, right = _inclusions(q)
    result = RelativeHeightCertificate(q, left, right,
                                       product_formula(a), product_formula(b))
    if not result.verify():
        raise ArithmeticError("Relative height certificate failed")
    return result


def main():
    for q in ((F(2, 3),), (F(12, 35),), (6,), (F(2, 3),)*2,
              (2, 3), (2, F(1, 3))):
        c = relative_height(q)
        print(f"{q}: indices {c.indices}, height {c.height}, "
              f"squared volumes {c.squared_covolumes}")
        print("  prime ledgers:", c.left_ledger.valuations, c.right_ledger.valuations)


if __name__ == "__main__":
    main()
