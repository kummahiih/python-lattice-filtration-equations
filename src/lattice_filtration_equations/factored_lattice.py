"""Exact local queries on unexpanded factored lattice families."""
from dataclasses import dataclass
from fractions import Fraction
from ._rational import native_rational
from .factored_metric import _exact


@dataclass(frozen=True)
class Family:
    """The basis row indices 2*i, 2*i+1 name a_i,b_i."""
    kind: str
    n: int
    rho: int | Fraction = 1
    t: int = 0

    def __post_init__(self):
        object.__setattr__(self, "rho", native_rational(self.rho))
        if (self.kind not in ("F", "B", "S") or type(self.n) is not int
                or self.n < 2 or type(self.rho) not in (int, Fraction)
                or self.rho <= 0 or type(self.t) is not int
                or (self.t not in (-1, 1) if self.kind == "S" else self.t != 0)):
            raise ValueError("outside the registered exact family")

    def index(self, row):
        if type(row) is not int or not 0 <= row < 2 * self.n:
            raise ValueError("row outside the basis")
        return divmod(row, 2)


@dataclass(frozen=True)
class RepeatedRectangle:
    """In each private block, selected row slots point to one feature slot.

    This is a factored rectangular category equation: the row/column
    selection is interpreted at one row, not expanded over all blocks.
    Labels of different blocks are disjoint by construction.
    """
    sides: tuple[int, ...]
    feature: str
    weight: int

    def at(self, block, side):
        if side in self.sides:
            return (self.feature, block), self.weight
        return None


@dataclass(frozen=True)
class FixedRectangle:
    rows: tuple[int, ...]
    feature: str
    weight: int

    def at(self, row):
        if row in self.rows:
            return (self.feature, 0), self.weight
        return None


@dataclass(frozen=True)
class WeightedGraph:
    """A union of disjoint edge sets with signed, nonzero payloads."""
    family: Family
    repeated: tuple[RepeatedRectangle, ...]
    fixed: tuple[FixedRectangle, ...]

    @classmethod
    def from_family(cls, family):
        repeated = (RepeatedRectangle((0, 1), "x", 1),)
        fixed = ()
        if family.kind == "B":
            fixed = (FixedRectangle((1, 2), "z", 1),)
        if family.kind == "S":
            repeated += (RepeatedRectangle((0,), "y", 1),
                         RepeatedRectangle((1,), "y", family.t))
        return cls(family, repeated, fixed)

    def neighbors(self, row):
        i, side = self.family.index(row)
        values = [r.at(i, side) for r in self.repeated]
        values.extend(r.at(row) for r in self.fixed)
        out = {}
        for pair in values:
            if pair is not None:
                key, value = pair
                if key in out or not value:
                    raise ValueError("the weighted graph must have unique nonzero edge payloads")
                out[key] = value
        return out

    def entry(self, i, j):
        a, b = self.neighbors(i), self.neighbors(j)
        return sum(a[k] * b[k] for k in a.keys() & b.keys()) + (
            self.family.rho if i == j else 0
        )


def conventional_entry(family, i, j):
    """Use a symbolic repeat of the local block and a rank-one bridge."""
    block_i, _ = family.index(i)
    block_j, _ = family.index(j)
    value = Fraction(family.rho) if i == j else Fraction(0)
    if block_i == block_j:
        if family.kind == "S":
            value += 2 if i == j else 1 + family.t
        else:
            value += 1
    if family.kind == "B" and i in (1, 2) and j in (1, 2):
        value += 1
    return value


class LocalOracle:
    """Cache demanded exact integer/Fraction entries, including zero."""
    def __init__(self, entry):
        self._entry = entry
        self.requested = {}

    def __call__(self, i, j):
        key = (min(i, j), max(i, j))
        if key not in self.requested:
            self.requested[key] = _exact(self._entry(*key))
        return self.requested[key]


def block_restriction(family, index, entry):
    """Read only one named two-row block."""
    if type(index) is not int or not 0 <= index < family.n:
        raise ValueError("block outside the basis")
    rows = (2 * index, 2 * index + 1)
    return tuple(tuple(_exact(entry(i, j)) for j in rows) for i in rows)


def quotient_restriction(entry, eliminated, rows):
    """Local principal restriction of the projected Gram, not of G.

    The oracle must return exact integers or Fractions. Normalize before
    division, whether the oracle is used directly or through a cache.
    """
    rows = tuple(rows)
    if eliminated in rows or len(set(rows)) != len(rows):
        raise ValueError("selected quotient rows must be distinct and survive")
    if not rows:
        return ()
    pivot = _exact(entry(eliminated, eliminated))
    if pivot <= 0:
        raise ValueError("the eliminated coordinate must have positive norm")
    w = {i: _exact(entry(i, eliminated)) for i in rows}
    return tuple(tuple(_exact(entry(i, j)) - w[i] * w[j] / pivot for j in rows)
                 for i in rows)


def quotient_answer(f):
    """Closed answer for rows a_0, a_1 after eliminating b_0."""
    rho = Fraction(f.rho)
    if f.kind == "F":
        value = rho + 1
        return ((value - 1 / value, Fraction(0)), (Fraction(0), value))
    if f.kind == "B":
        value = rho + 2
        cross = -1 / value
        return ((rho + 1 + cross, cross), (cross, value + cross))
    value = rho + 2
    z = Fraction(0)
    return ((value - (1 + f.t) ** 2 / value, z), (z, value))


def partition_label(f):
    """Factored finest orthogonal coordinate-row partition."""
    if f.kind == "B":
        return "join first two blocks"
    if f.kind == "S" and f.t == -1:
        return "singleton rows"
    return "two rows per block"


def cases(n, rho=1):
    return (Family("F", n, rho), Family("B", n, rho),
            Family("S", n, rho, -1), Family("S", n, rho, 1))


def diagnostics():
    rows = []
    for n in (2, 8, 32):
        for f in cases(n):
            matrix = LocalOracle(lambda i, j: conventional_entry(f, i, j))
            graph = LocalOracle(WeightedGraph.from_family(f).entry)
            a = quotient_restriction(matrix, 1, (0, 2))
            b = quotient_restriction(graph, 1, (0, 2))
            if a != b or a != quotient_answer(f):
                raise ArithmeticError("factored evaluators disagree")
            rows.append(dict(n=n, family=f.kind if f.kind != "S" else f"S({f.t:+d})",
                             conventional=len(matrix.requested), category=len(graph.requested),
                             dense_reference=n * (2 * n + 1),
                             coefficient_table_materialized=False))
    return rows


if __name__ == "__main__":
    import json
    print(json.dumps(diagnostics(), indent=2))
