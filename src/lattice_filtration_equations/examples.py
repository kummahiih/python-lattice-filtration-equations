"""Worked lattice examples and a small reproducible solver comparison.

All coordinate sublattices are saturated in a specified orthogonal ambient
lattice. Edges mean strict inclusion, not a linear map or a quotient.
"""
from dataclasses import dataclass
from math import prod
from fractions import Fraction
from time import perf_counter
from typing import Any

from category_equations import from_operator
from .filtration import canonical_filtration
from .semantics import context_equal
from .saturation import saturate


@dataclass(frozen=True)
class CoordinateLattice:
    """A coordinate sublattice of one fixed orthogonal ambient lattice."""
    lengths_sq: tuple[int, ...]
    axes: frozenset[int]

    def __post_init__(self):
        if not self.lengths_sq or any(type(x) is not int or x <= 0
                                      for x in self.lengths_sq):
            raise ValueError("Expected positive integer squared lengths")
        if any(type(i) is not int or not 1 <= i <= len(self.lengths_sq)
               for i in self.axes):
            raise ValueError("Axes are one-based ambient coordinates")

    @property
    def rank(self):
        return len(self.axes)

    @property
    def det_squared(self):
        return prod(self.lengths_sq[i-1] for i in self.axes)

    def includes(self, other):
        return self.lengths_sq == other.lengths_sq and other.axes <= self.axes

    def quotient(self, smaller):
        if not self.includes(smaller):
            raise ValueError("Not a nested coordinate sublattice")
        return CoordinateLattice(self.lengths_sq, self.axes - smaller.axes)

    def compare_slope(self, other):
        if not self.rank or not other.rank:
            raise ValueError("Slope of rank zero is undefined")
        a = self.det_squared ** other.rank
        b = other.det_squared ** self.rank
        return (a > b) - (a < b)


@dataclass
class WorkedExample:
    name: str
    nodes: dict[str, CoordinateLattice]
    I: Any
    O: Any
    C: Any
    expanded: Any
    compact: Any

    def check_inclusions(self, term):
        """Check every edge is strict inclusion in the named ambient lattice.

        Exposed sinks and sources are interfaces, not additional edges.
        """
        for e in term.operations:
            if e.source not in self.nodes or e.sink not in self.nodes:
                return False
            a, b = self.nodes[e.source], self.nodes[e.sink]
            if not b.includes(a) or a.axes == b.axes:
                return False
        return True

    def verify(self):
        return (self.check_inclusions(self.expanded)
                and self.check_inclusions(self.compact)
                and context_equal(self.expanded, self.compact))


def _context(lengths, labels):
    I, O, C = from_operator(lambda a, b: None)
    nodes = {name: CoordinateLattice(lengths, frozenset(axes))
             for name, axes in labels.items()}
    return nodes, I, O, C


def equal_slope_diamond():
    """Two refinements of a single semistable block, plus its direct inclusion."""
    nodes, I, O, C = _context((1,4,4,16), {
        "Z": (), "A": (1,), "P": (1,2), "Q": (1,3),
        "B": (1,2,3), "L": (1,2,3,4)})
    expanded = C("A")*C("P")*C("B") + C("A")*C("Q")*C("B") + C("A")*C("B")
    compact = C("A")*(C("P","Q")+I)*C("B")
    return WorkedExample("equal-slope diamond", nodes, I, O, C, expanded, compact)


def terminated_diamond():
    """Same geometry; the final sublattice is not an exposed output."""
    e = equal_slope_diamond()
    return WorkedExample("terminated diamond", e.nodes, e.I, e.O, e.C,
                         e.expanded * e.O, e.compact * e.O)


def subtract_shortcut():
    """Remove only a declared inclusion edge, keeping both interfaces."""
    e = equal_slope_diamond()
    C, O = e.C, e.O
    # Subtracting a star removes its endpoints as well as its edge.
    # Restore the two ports without restoring the edge.
    expanded = e.compact - C("A")*C("B") + C("A")*O + O*C("B")
    compact = C("A")*C("P","Q")*C("B")
    return WorkedExample("remove direct inclusion", e.nodes, e.I, O, C,
                         expanded, compact)


def inclusion_fan():
    """Two coordinate lines have six shared superspaces and one private each.

    The common superspaces have distinct coordinate sets; not every listed
    inclusion is a cover. This example intentionally has noncanonical
    branches, but all edges are genuine lattice inclusions.
    """
    labels = {"a": (1,), "b": (2,),
              "u": (1,3), "v": (2,4)}
    for k in range(3,9):
        labels[str(k)] = (1,2,k)
    nodes, I, O, C = _context((1,1,4,4,9,9,16,16), labels)
    common = tuple(str(k) for k in range(3,9))
    expanded = C("a")*C(*common,"u") + C("b")*C(*common,"v")
    compact = C("a","b")*C(*common) + C("a")*C("u") + C("b")*C("v")
    return WorkedExample("shared inclusion fan", nodes, I, O, C, expanded, compact)


def orthogonal_filtration(lengths_sq=(1,4,4,16)):
    """Attach coordinate lattices and projected quotients to exact stages."""
    lengths_sq = tuple(lengths_sq)
    g = [[x if i == j else 0 for j in range(len(lengths_sq))]
         for i, x in enumerate(lengths_sq)]
    stages = canonical_filtration(g)
    lattices = tuple(CoordinateLattice(lengths_sq, frozenset(
        next(i+1 for i, x in enumerate(v) if x) for v in s.basis)) for s in stages)
    quotients = tuple(b.quotient(a) for a,b in zip(lattices,lattices[1:]))
    return stages, lattices, quotients


def sheared_blocks():
    """A non-diagonal rank-four Gram with an explicit orthogonal basis.

    Columns (1,-1),(2,-1) in each block form a unimodular basis.
    This is a certified change of basis for this example, not a general
    rank-four filtration algorithm.
    """
    g = ((5,6,0,0),(6,8,0,0),(0,0,20,24),(0,0,24,32))
    basis = ((1,-1,0,0),(2,-1,0,0),(0,0,1,-1),(0,0,2,-1))
    transformed = tuple(tuple(sum(u[i]*g[i][j]*v[j]
                                  for i in range(4) for j in range(4))
                              for v in basis) for u in basis)
    stages = canonical_filtration(transformed)
    original_coordinates = tuple(tuple(tuple(
        sum(v[k]*basis[k][i] for k in range(4)) for i in range(4))
        for v in s.basis) for s in stages)
    return g, basis, transformed, stages, original_coordinates


def compare_modes(example, max_rounds=3, max_nodes=1000):
    """Report cost and search statistics; timings are observational only."""
    rows = []
    for mode in ("plain", "intersection", "lattice"):
        start = perf_counter()
        result = saturate(example.expanded, mode=mode,
                          max_rounds=max_rounds, max_nodes=max_nodes)
        seconds = perf_counter() - start
        if not result.verify() or not example.check_inclusions(result.expression):
            raise AssertionError("Invalid symbolic optimization")
        rows.append((mode, result, seconds))
    return rows


def main():
    for factory in (equal_slope_diamond, terminated_diamond,
                    subtract_shortcut, inclusion_fan):
        example = factory()
        assert example.verify()
        print("\n" + example.name)
        print("expanded:", example.expanded)
        print("human form:", example.compact)
        for mode, r, seconds in compare_modes(example):
            print(f"{mode:12} cost {r.original_cost:3} -> {r.cost:3}"
                  f"  nodes={r.created_enodes:4}  proposals={r.proposals:4}"
                  f"  {r.stop_reason:12}  {seconds:.6f}s")
            print("  ", r.expression)


if __name__ == "__main__":
    main()
