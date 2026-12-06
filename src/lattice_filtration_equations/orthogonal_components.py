"""CXXXIII: exact orthogonal component and triangular correction certificates."""
from dataclasses import dataclass
from fractions import Fraction as F

from .dual_examples import inverse
from .symbolic_maps import atom, prove_equal
from .tensor_geometry import tensor_product
from .transformations import Lattice, LatticeMap, exact_matrix, identity_matrix, matmul, transpose


def _add(a, b):
    return tuple(tuple(x+y for x, y in zip(u, v)) for u, v in zip(a, b))


def _scale(a, c):
    return tuple(tuple(c*x for x in row) for row in a)


def _zero(a):
    return all(x == 0 for row in a for x in row)


def _exact_tree(value):
    """Reject mutable containers and permissive float/bool equality."""
    if type(value) is tuple:
        return all(_exact_tree(x) for x in value)
    return type(value) in (int, F)


def _immutable_matrix(matrix, rows, columns):
    if (type(matrix) is not tuple
            or any(type(row) is not tuple for row in matrix)):
        raise ValueError("Expected an immutable exact coefficient matrix")
    return exact_matrix(matrix, rows, columns)


@dataclass(frozen=True)
class Component:
    """Rational reference in replacement charts, with later correction factors.

    Each correction is (later component index, rational matrix from that
    component's target to this target). No equivariance is inferred.
    """

    reference: tuple
    replacement: LatticeMap
    corrections: tuple = ()


def _data(components, max_entries):
    if type(max_entries) is not int or max_entries < 1:
        raise ValueError("Expected positive entry budget")
    if (type(components) is not tuple or not components
            or not all(isinstance(c, Component) and isinstance(c.replacement, LatticeMap)
                       for c in components)):
        raise ValueError("Expected immutable nonempty typed components")
    source = components[0].replacement.source
    n = source.rank
    if n*n > max_entries:
        raise ValueError("Ambient metric exceeds entry budget")
    if (any(c.replacement.source != source for c in components)
            or sum(c.replacement.target.rank for c in components) != n):
        raise ValueError("Expected common source and total target rank equal to ambient rank")
    refs = tuple(_immutable_matrix(c.reference, c.replacement.target.rank, n)
                 for c in components)
    ginv = inverse(source.gram)
    adjoints = tuple(matmul(ginv, matmul(transpose(r), c.replacement.target.gram))
                     for c, r in zip(components, refs))
    scales, projectors = [], []
    for i, (c, r, adj) in enumerate(zip(components, refs, adjoints)):
        rr = matmul(r, adj)
        p = rr[0][0]
        if p <= 0 or rr != _scale(identity_matrix(c.replacement.target.rank), p):
            raise ValueError("Component must have a positive scalar adjoint product")
        if any(not _zero(matmul(r, a)) for j, a in enumerate(adjoints) if j != i):
            raise ValueError("Components are not mutually orthogonal")
        scales.append(p)
        projectors.append(_scale(matmul(adj, r), 1/p))
        if (type(c.corrections) is not tuple
                or len(c.corrections) > len(components)-i-1
                or any(type(pair) is not tuple or len(pair) != 2
                       for pair in c.corrections)):
            raise ValueError("Expected immutable later corrections")
        previous = i
        corrected = r
        for j, h in c.corrections:
            if type(j) is not int or not previous < j < len(components):
                raise ValueError("Corrections must refer to distinct strictly later components in order")
            h = _immutable_matrix(h, c.replacement.target.rank,
                             components[j].replacement.target.rank)
            corrected = _add(corrected, matmul(h, refs[j]))
            previous = j
        if corrected != c.replacement.matrix:
            raise ValueError("Triangular correction identity failed")
    prefix = _scale(identity_matrix(n), 0)
    prefixes = []
    for i, p in enumerate(projectors):
        prefix = _add(prefix, p)
        # Replay equality on the entire rational ordered prefix, not only
        # on examples or on the component's own orthogonal summand.
        if (matmul(refs[i], prefix) != matmul(components[i].replacement.matrix, prefix)
                or any(not _zero(matmul(r, prefix)) for r in refs[i+1:])):
            raise ArithmeticError("Ordered kernel agreement failed")
        prefixes.append(prefix)
    if prefix != identity_matrix(n):
        raise ValueError("Components have a nontrivial common kernel")
    return tuple(adjoints), tuple(scales), tuple(projectors), tuple(prefixes)


@dataclass(frozen=True)
class OrthogonalComponents:
    components: tuple
    max_entries: int
    adjoints: tuple
    scales_squared: tuple
    projectors: tuple
    prefixes: tuple

    def verify(self):
        try:
            stored = (self.adjoints, self.scales_squared, self.projectors,
                      self.prefixes)
            if not _exact_tree(stored):
                return False
            return _data(self.components, self.max_entries) == stored
        except (ValueError, TypeError, AttributeError, IndexError, ArithmeticError):
            return False

    def restricted_map(self, index, entry):
        """Materialize integral equality after checking every later component."""
        if (not self.verify() or type(index) is not int
                or not 0 <= index < len(self.components)
                or not isinstance(entry, LatticeMap)
                or entry.target != self.components[0].replacement.source):
            raise ValueError("Invalid component or typed entry")
        if any(not _zero(matmul(c.reference, entry.matrix))
               for c in self.components[index+1:]):
            raise ValueError("Entry does not lie in the ordered kernel")
        c = self.components[index]
        direct = LatticeMap(entry.source, c.replacement.target,
                            matmul(c.reference, entry.matrix))
        if direct != entry.then(c.replacement):
            raise ArithmeticError("Restricted integral equality failed")
        return direct

    def restricted_expressions(self, index, entry):
        direct = self.restricted_map(index, entry)
        a = atom("entry", entry).then(atom("elementary-replacement",
                                           self.components[index].replacement))
        b = atom("restricted-reference", direct)
        if not prove_equal(a, b):
            raise ArithmeticError("Restricted symbolic equality failed")
        return a, b


def certify_components(components, *, max_entries=4096):
    """Check supplied orthogonal scaled components and triangular replacements.

    The squared operator norm of each reference, and of its replacement
    restricted to the corresponding ordered real prefix, is scales_squared[i].
    This is not a general Weyl decomposition or a canonical flag solver.
    """
    return OrthogonalComponents(components, max_entries, *_data(components, max_entries))


def tensor_example():
    l = Lattice("Z2", ((1, 0), (0, 1)))
    x = tensor_product(l, l).materialize(name="X")
    s = Lattice("Sym", ((1, 0, 0), (0, 2, 0), (0, 0, 1)))
    t = Lattice("Alt", ((1,),))
    r = ((1, 0, 0, 0), (0, F(1, 2), F(1, 2), 0), (0, 0, 0, 1))
    e = LatticeMap(x, s, ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1)))
    b = LatticeMap(x, t, ((0, 1, -1, 0),))
    c = certify_components((Component(r, e, ((1, ((0,), (F(1, 2),), (0,))),)),
                            Component(b.matrix, b)))
    j = LatticeMap(s, x, ((1, 0, 0), (0, 1, 0), (0, 1, 0), (0, 0, 1)))
    return c, j


def same_target_example():
    x = Lattice("H", ((2, 1), (1, 2)))
    t = Lattice("line", ((1,),))
    a = LatticeMap(x, t, ((1, 0),))
    b = LatticeMap(x, t, ((1, 1),))
    c = certify_components((Component(((F(1, 2), F(-1, 2)),), a,
                                      ((1, ((F(1, 2),),)),)),
                            Component(b.matrix, b)))
    j = LatticeMap(Lattice("short", ((2,),)), x, ((1,), (-1,)))
    return c, j


def main():
    for c, j in (tensor_example(), same_target_example()):
        print("Squared norm scales:", c.scales_squared)
        print("Restricted agreement:", c.verify(), c.restricted_map(0, j).matrix)
        a, b = c.restricted_expressions(0, j)
        assert prove_equal(a, b)


if __name__ == "__main__":
    main()
