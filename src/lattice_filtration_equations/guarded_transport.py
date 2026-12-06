"""CXXXI: tensor and exterior transport of guarded lattice maps."""
from dataclasses import dataclass
from itertools import combinations
from math import comb

from .dual_examples import determinant
from .exterior_geometry import exterior_map
from .guarded_composition import GuardedComposition, compose_guarded
from .ordered_kernel import OrderedKernelCertificate, certify_ordered_kernel
from .symbolic_maps import atom, prove_equal
from .tensor_geometry import tensor_product
from .transformations import Lattice, LatticeMap, exact_matrix, identity_matrix, matmul


def _budget(n, ranks):
    if type(n) is not int or n < 1:
        raise ValueError("Expected positive integer entry budget")
    if max(ranks)**2 > n:
        raise ValueError("Transport matrix or metric exceeds entry budget")


def _kron(a, b):
    return tuple(tuple(x*y for x in row_a for y in row_b)
                 for row_a in a for row_b in b)


def _tensor_lattice(a, b, budget):
    return tensor_product(a, b).materialize(
        name=f"tensor:{len(a.name)}:{a.name}:{b.name}", max_entries=budget)


def _tensor_map(a, b, budget):
    _budget(budget, (a.source.rank*b.source.rank, a.target.rank*b.target.rank))
    return LatticeMap(_tensor_lattice(a.source, b.source, budget),
                      _tensor_lattice(a.target, b.target, budget),
                      _kron(a.matrix, b.matrix))


def _compound(a, k):
    return tuple(tuple(determinant(tuple(tuple(a[i][j] for j in js) for i in ii))
                       for js in combinations(range(len(a[0])), k))
                 for ii in combinations(range(len(a)), k))


def _transport(composition, entry, kind, parameter, budget):
    if isinstance(composition, OrderedKernelCertificate):
        composition = compose_guarded(composition)
    if not isinstance(composition, GuardedComposition):
        raise ValueError("Expected a guarded composition or ordered-kernel certificate")
    restricted = composition.restricted_map(entry)
    e = composition.replacement
    if kind == "tensor":
        if not isinstance(parameter, LatticeMap):
            raise ValueError("Expected a typed tensor factor map")
        f = parameter
        _budget(budget, (entry.source.rank*f.source.rank, e.source.rank*f.source.rank,
                         e.target.rank*f.target.rank))
        j = _tensor_map(entry, LatticeMap.identity(f.source), budget)
        replacement = _tensor_map(e, f, budget)
        reference = _kron(composition.reference, f.matrix)
        direct = _tensor_map(restricted, f, budget)
        # Rightmost factor varies fastest; every coefficient row must satisfy
        # every original pulled-back guard, not merely one row.
        for guard in composition.guards:
            detector = _kron(guard.matrix, identity_matrix(f.source.rank))
            if any(x != 0 for row in matmul(detector, j.matrix) for x in row):
                raise ArithmeticError("Tensor guard transport failed")
    elif kind == "exterior":
        k = parameter
        if type(k) is not int or not 1 <= k <= min(
                entry.source.rank, e.source.rank, e.target.rank):
            raise ValueError("Expected positive grade supported by all three lattices")
        _budget(budget, tuple(comb(n, k) for n in
                              (entry.source.rank, e.source.rank, e.target.rank)))
        j = exterior_map(entry, k, max_entries=budget)
        replacement = exterior_map(e, k, max_entries=budget)
        reference = _compound(composition.reference, k)
        direct = exterior_map(restricted, k, max_entries=budget)
    else:
        raise ValueError("Unknown transport")
    if j.then(replacement) != direct or matmul(reference, j.matrix) != direct.matrix:
        raise ArithmeticError("Transported restricted maps disagree")
    return j, replacement, reference, direct


@dataclass(frozen=True)
class GuardedTransport:
    composition: GuardedComposition
    entry: LatticeMap
    kind: str
    parameter: object
    max_entries: int
    lifted_entry: LatticeMap
    replacement: LatticeMap
    reference: tuple
    restricted: LatticeMap

    def verify(self):
        try:
            if (not isinstance(self.composition, GuardedComposition)
                    or not isinstance(self.replacement, LatticeMap)
                    or type(self.reference) is not tuple
                    or any(type(row) is not tuple for row in self.reference)):
                return False
            reference = exact_matrix(self.reference, self.replacement.target.rank,
                                     self.replacement.source.rank)
            return _transport(self.composition, self.entry, self.kind,
                              self.parameter, self.max_entries) == (
                self.lifted_entry, self.replacement, reference, self.restricted)
        except (ValueError, TypeError, AttributeError, IndexError, ArithmeticError):
            return False

    def restricted_expressions(self):
        if not self.verify():
            raise ValueError("Invalid guarded transport")
        left = atom("lifted-entry", self.lifted_entry).then(
            atom("lifted-replacement", self.replacement))
        right = atom("lifted-reference-restricted", self.restricted)
        if not prove_equal(left, right):
            raise ArithmeticError("Restricted expression mismatch")
        return left, right


def _certificate(composition, entry, kind, parameter, max_entries):
    if isinstance(composition, OrderedKernelCertificate):
        composition = compose_guarded(composition)
    return GuardedTransport(composition, entry, kind, parameter, max_entries,
                            *_transport(composition, entry, kind, parameter, max_entries))


def tensor_transport(composition, entry, factor, *, max_entries=4096):
    return _certificate(composition, entry, "tensor", factor, max_entries)


def exterior_transport(composition, entry, grade, *, max_entries=4096):
    return _certificate(composition, entry, "exterior", grade, max_entries)


def later_pair_rows(outer, inner, selected):
    """Finite scalar-block model of lexicographic ordered-kernel composition.

    Each outer matrix maps a common coefficient space to an inner source.
    Inner blocks are lists of row matrices, collectively injective for
    every outer block. Return ALL later composite rows in pair order.
    This checks the linear-algebra premise, not representation theory.
    """
    from sympy import Matrix
    if not isinstance(outer, tuple) or not outer or not isinstance(inner, tuple) or len(outer) != len(inner):
        raise ValueError("Expected matching nonempty outer and inner blocks")
    if not isinstance(selected, tuple) or len(selected) != 2 or any(type(i) is not int for i in selected):
        raise ValueError("Expected a pair index")
    if not outer[0] or not outer[0][0]:
        raise ValueError("Expected nonempty component matrices")
    n = len(outer[0][0])
    rows = []
    found = False
    for i, (a, blocks) in enumerate(zip(outer, inner)):
        a = exact_matrix(a, len(a), n)
        if not a or not n or not isinstance(blocks, tuple) or not blocks:
            raise ValueError("Expected nonempty component matrices")
        combined = []
        for j, b in enumerate(blocks):
            b = exact_matrix(b, len(b), len(a))
            if not b:
                raise ValueError("Empty inner component")
            combined.extend(b)
            if (i, j) == selected:
                found = True
            if (i, j) > selected:
                rows.extend(matmul(b, a))
        if Matrix(combined).rank() != len(a):
            raise ValueError("Inner component family is not jointly injective")
    if not found:
        raise ValueError("Unknown pair index")
    return tuple(rows)


def worked_example():
    l = Lattice("L3", ((1, 0, 0), (0, 1, 0), (0, 0, 4)))
    t = Lattice("T3", l.gram)
    b = LatticeMap(l, Lattice("B", ((4,),)), ((0, 0, 1),))
    e = LatticeMap(l, t, ((1, 0, 1), (0, 1, 0), (0, 0, 1)))
    c = certify_ordered_kernel(((1, 0, 0), (0, 1, 0), (0, 0, 1)), e, b)
    f = LatticeMap.identity(Lattice("F", ((2, 1), (1, 2))))
    return tensor_transport(c, c.inclusion, f), exterior_transport(c, c.inclusion, 2)


def main():
    for c in worked_example():
        print(c.kind, c.verify(), c.restricted.matrix)
        assert c.verify()


if __name__ == "__main__":
    main()
