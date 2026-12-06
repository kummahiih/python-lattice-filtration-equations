"""CXVIII: common congruence kernels of finite rational deformations."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm

from sympy import Matrix, Rational, eye
from sympy.matrices.normalforms import hermite_normal_form

from .denominator_clearing import LocalCorrectionCertificate, _vp_positive
from .degree_laws import index_identity
from .geometry import geometric_from_operator, geometric_lattice
from .level_geometry import LevelStructure
from .rational_product_formula import MAX_COMPONENT, ProductFormulaCertificate, product_formula
from .rational_twists import FiniteRationalTwists, RationalTwist
from .transformations import Lattice, LatticeMap, identity_matrix


def _conditions(model, schedule):
    if type(model) is not FiniteRationalTwists:
        raise ValueError("Expected a finite rational twist model")
    seen, normalized, rows = set(), [], []
    for prime, names in schedule:
        p, selected = model._allowed(prime, names)
        if p in seen:
            raise ValueError("Duplicate prime in schedule")
        seen.add(p)
        normalized.append((p, tuple(t.name for t in selected)))
        for t in selected:
            for row in t.matrix:
                d = lcm(*(x.denominator for x in row))
                modulus = p**_vp_positive(d, p)
                if modulus > MAX_COMPONENT:
                    raise ValueError("Congruence modulus exceeds CX bound")
                if modulus > 1:
                    a = tuple(int(d*x) % modulus for x in row)
                    rows.append((modulus, a))
    return tuple(sorted(normalized)), tuple(sorted(set(rows)))


def _kernel(n, conditions):
    # The dual of Z^n + sum Z(a/m) is exactly the congruence kernel.
    d = lcm(*(m for m, _ in conditions))
    if d > MAX_COMPONENT:
        raise ValueError("Common modulus exceeds CX bound")
    generators = d*eye(n)
    for m, a in conditions:
        generators = generators.row_join(Matrix([(d//m)*x for x in a]))
    h = hermite_normal_form(generators)
    dual = d*h.inv().T
    if any(x.q != 1 for x in dual):
        raise ArithmeticError("Congruence kernel is not integral")
    return tuple(tuple(int(x) for x in row) for row in dual.tolist())


def _data(model, schedule):
    schedule, conditions = _conditions(model, schedule)
    n = model.rank
    lattice = Lattice("standard", identity_matrix(n))
    level = LevelStructure(lattice, _kernel(n, conditions))
    inclusion = LatticeMap(level.kernel_lattice(), lattice, level.kernel)
    ledger = product_formula(level.order)
    if not inclusion.is_isometric_embedding or index_identity(inclusion)[0] != level.order:
        raise ArithmeticError("Kernel index identity failed")
    witnesses = []
    for p, names in schedule:
        checked = model.common_corrections(identity_matrix(n), level.kernel, p, names)
        loss = dict(ledger.valuations).get(p, 0)
        if any(not w.verify() or w.loss != loss for _, w in checked):
            raise ArithmeticError("Common local correction failed")
        witnesses.append((p, checked))
    if not {p for p, _ in ledger.valuations} <= {p for p, _ in schedule}:
        raise ArithmeticError("Unexpected prime in common kernel index")
    return schedule, conditions, level, inclusion, ledger, tuple(witnesses)


@dataclass(frozen=True)
class ArithmeticDeformation:
    model: FiniteRationalTwists
    schedule: tuple
    conditions: tuple
    level: LevelStructure
    inclusion: LatticeMap
    ledger: object
    witnesses: tuple

    @property
    def index(self):
        return self.level.order

    def geometric_term(self, name):
        """Actual image basis in coordinate Euclidean space, not target metric."""
        twist = next(t for t in self.model.twists if t.name == name)
        _, _, C = geometric_from_operator(self.model.rank)
        columns = tuple(tuple(Rational(x.numerator, x.denominator) for x in col)
                        for col in zip(*twist.matrix))
        term = C(*columns)
        if set(geometric_lattice(term).basis) != set(columns):
            raise ArithmeticError("Geometric coordinate basis changed")
        return term

    def verify(self):
        try:
            if (type(self.schedule) is not tuple or type(self.conditions) is not tuple
                    or type(self.witnesses) is not tuple
                    or type(self.level) is not LevelStructure
                    or type(self.inclusion) is not LatticeMap
                    or type(self.ledger) is not ProductFormulaCertificate
                    or not self.ledger.verify()):
                return False
            for entry in self.schedule:
                if (type(entry) is not tuple or len(entry)!=2
                        or type(entry[0]) is not int or type(entry[1]) is not tuple
                        or any(type(name) is not str for name in entry[1])):
                    return False
            for entry in self.conditions:
                if (type(entry) is not tuple or len(entry)!=2
                        or type(entry[0]) is not int or type(entry[1]) is not tuple
                        or any(type(x) is not int for x in entry[1])):
                    return False
            for entry in self.witnesses:
                if (type(entry) is not tuple or len(entry)!=2
                        or type(entry[0]) is not int or type(entry[1]) is not tuple):
                    return False
                for item in entry[1]:
                    if (type(item) is not tuple or len(item)!=2
                            or type(item[0]) is not str
                            or type(item[1]) is not LocalCorrectionCertificate
                            or not item[1].verify()):
                        return False
            expected = _data(self.model, self.schedule)
            return ((self.schedule, self.conditions, self.level, self.inclusion,
                     self.ledger, self.witnesses) == expected
                    and self.ledger.verify())
        except (ValueError, ArithmeticError, TypeError, AttributeError):
            return False


def arithmetic_deformation(model, schedule):
    """Entire common integer kernel, ranks one and two, finite prime schedule."""
    return ArithmeticDeformation(model, *_data(model, schedule))


def shear_example():
    g = ((1, 0), (0, 1))
    return FiniteRationalTwists((
        RationalTwist(Lattice("I", g), identity_matrix(2)),
        RationalTwist(Lattice("X", g), ((1, F(1, 2)), (0, 1))),
        RationalTwist(Lattice("Y", g), ((1, 0), (F(1, 2), 1))),
    ))


def main():
    m = shear_example()
    for names in (("I", "X"), ("I", "Y"), ("I", "X", "Y")):
        c = arithmetic_deformation(m, ((2, names),))
        print(names, "kernel", c.level.kernel, "index", c.index,
              "verified", c.verify())


if __name__ == "__main__":
    main()
