"""CXVI: exact elementary index-covolume bounds, with finite rational twists."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import prod

from .advanced_examples import matmul
from .gram_bounds import GramCorrectionCertificate, _exact_rows, gram_bound, gram_correction
from .rational_product_formula import ProductFormulaCertificate, product_formula
from .rational_twists import FiniteRationalTwists, worked_example
from .transformations import Lattice, exact_matrix, identity_matrix


def _global_data(family, correction):
    y = tuple(tuple(row) for row in family)
    if len(y) not in (1, 2):
        raise ValueError("Expected standard ambient rank one or two")
    lattice = Lattice("standard", identity_matrix(len(y)))
    w = gram_correction(lattice, y, correction)
    if any(x.denominator != 1 for row in w.correction for x in row):
        raise ValueError("Global correction must be integral")
    if any(x.denominator != 1 for row in w.after.family for x in row):
        raise ValueError("Corrected columns must be integral")
    if w.after.volume_squared.denominator != 1 or w.after.volume_squared < 1:
        raise ArithmeticError("Positive integral Gram determinant expected")
    return w


@dataclass(frozen=True)
class GlobalIndexCovolume:
    gram: object

    @property
    def product(self):
        return self.gram.before.volume_squared * self.gram.determinant_squared

    def verify(self):
        try:
            return (type(self.gram) is GramCorrectionCertificate
                    and self.gram.verify()
                    and self.gram == _global_data(self.gram.before.family, self.gram.correction)
                    and self.product == self.gram.after.volume_squared >= 1)
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def global_index_covolume(family, correction):
    """Integral supplied correction of independent rational columns."""
    return GlobalIndexCovolume(_global_data(family, correction))


@dataclass(frozen=True)
class PrimeBudget:
    prime: int
    allowed: tuple[str, ...]
    selected: str
    correction: tuple
    loss: int
    ratio: F
    volume_exponent: int
    corrected_gram_det: F


def _valuation(value, prime):
    return dict(product_formula(value).valuations).get(prime, 0)


def _prime_budget(model, y, prime, allowed, selected, correction, d):
    allowed = tuple(allowed)
    if selected not in allowed:
        raise ValueError("Selected twist must be allowed")
    witnesses = dict(model.common_corrections(y, correction, prime, allowed))
    w = witnesses[selected]
    twist = next(t for t in model.twists if t.name == selected)
    corrected = gram_bound(twist.metric, w.corrected).volume_squared
    z = twist.volume_squared
    ratio = 1/z
    loss = w.loss
    if corrected != z*d*abs_det_squared(w.correction):
        raise ArithmeticError("Twist determinant identity failed")
    if corrected <= 0 or corrected.denominator % prime == 0:
        raise ArithmeticError("Corrected Gram determinant must be positive and p-integral")
    exponent = max(0, -_valuation(ratio, prime))
    if _valuation(d, prime) + 2*loss + exponent < 0:
        raise ArithmeticError("Local determinant budget failed")
    return PrimeBudget(prime, allowed, selected, w.correction, loss, ratio,
                       exponent, corrected)


def abs_det_squared(matrix):
    from .dual_examples import determinant
    return determinant(matrix)**2


def _finite_data(model, family, schedule):
    if type(model) is not FiniteRationalTwists:
        raise ValueError("Expected a finite rational twist model")
    n = model.rank
    y = exact_matrix(family, n, n)
    d = gram_bound(Lattice("standard", identity_matrix(n)), y).volume_squared
    if not d:
        raise ValueError("Expected a full independent basis")
    ledger = product_formula(d)
    required = {p for row in y for x in row
                for p, _ in product_formula(x.denominator).valuations}
    budgets = []
    seen = set()
    for p, allowed, selected, correction in schedule:
        if p in seen:
            raise ValueError("Duplicate prime budget")
        budget = _prime_budget(model, y, p, allowed, selected, correction, d)
        budgets.append(budget)
        seen.add(p)
    if not required <= seen:
        raise ValueError("Missing denominator prime")
    # At unlisted primes use identity alone, with identity correction.
    # All coordinates are then integral, so no additional loss is needed.
    index = prod(b.prime**b.loss for b in budgets)
    volume = prod(b.prime**b.volume_exponent for b in budgets)
    product = d*index**2*volume
    if product.denominator != 1 or product < 1:
        raise ArithmeticError("Global rational product-formula budget failed")
    return y, tuple(sorted(budgets, key=lambda b: b.prime)), ledger, index, volume


@dataclass(frozen=True)
class FiniteIndexCovolume:
    model: FiniteRationalTwists
    family: tuple
    budgets: tuple[PrimeBudget, ...]
    determinant_ledger: object
    index_factor: int
    volume_factor: int

    @property
    def gram_det(self):
        return self.determinant_ledger.value

    @property
    def product(self):
        return self.gram_det * self.index_factor**2 * self.volume_factor

    def verify(self):
        try:
            if (not _exact_rows(self.family) or type(self.budgets) is not tuple
                    or type(self.determinant_ledger) is not ProductFormulaCertificate
                    or type(self.index_factor) is not int
                    or type(self.volume_factor) is not int
                    or not self.determinant_ledger.verify()):
                return False
            for b in self.budgets:
                if (type(b) is not PrimeBudget or type(b.prime) is not int
                        or type(b.allowed) is not tuple
                        or any(type(name) is not str for name in b.allowed)
                        or type(b.selected) is not str
                        or not _exact_rows(b.correction)
                        or type(b.loss) is not int
                        or type(b.volume_exponent) is not int
                        or type(b.ratio) not in (int,F)
                        or type(b.corrected_gram_det) not in (int,F)):
                    return False
            schedule = tuple((b.prime, b.allowed, b.selected, b.correction)
                             for b in self.budgets)
            expected = _finite_data(self.model, self.family, schedule)
            return ((self.family, self.budgets, self.determinant_ledger,
                     self.index_factor, self.volume_factor) == expected
                    and self.determinant_ledger.verify() and self.product >= 1)
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def finite_index_covolume(model, family, schedule):
    """No auxiliary columns; identity alone at every unlisted prime.

    Each entry is (prime, allowed names, selected name, correction).
    Factorization uses CX's bounded rational domain. No minimality claim.
    """
    return FiniteIndexCovolume(model, *_finite_data(model, family, schedule))


def main():
    y = ((F(1, 2), 0), (0, 1))
    u = ((2, 0), (0, 1))
    print("identity correction product:", global_index_covolume(y, u).product)
    print("strict product:", global_index_covolume(((F(3, 2), 0), (0, 1)), u).product)
    model = worked_example()
    c = finite_index_covolume(model, y, ((2, ("I", "T"), "T", ((4, 0), (0, 1))),))
    print("twisted budget:", c.gram_det, c.index_factor, c.volume_factor, c.product)


if __name__ == "__main__":
    main()
