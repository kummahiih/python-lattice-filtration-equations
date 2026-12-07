"""CXXX: compositional guards for exact lattice transformations."""

from dataclasses import dataclass

from sympy import Matrix

from .block_union_guards import BlockGuardWitness
from .ordered_kernel import OrderedKernelCertificate, worked_example as ordered_example
from .symbolic_maps import atom, prove_equal
from .transformations import Lattice, LatticeMap, exact_matrix, identity_matrix, matmul


def _replacement(step):
    if isinstance(step, LatticeMap):
        return step
    if isinstance(step, OrderedKernelCertificate) and step.verify():
        return step.replacement
    if type(step) is BlockGuardWitness and step.verify():
        return step.candidate.replacement
    raise ValueError("Expected an integral map or verified guard certificate")


def _compose(steps):
    if not isinstance(steps, tuple) or not steps:
        raise ValueError("Expected a nonempty immutable sequence of steps")
    if not any(isinstance(s, (OrderedKernelCertificate, BlockGuardWitness)) for s in steps):
        raise ValueError("Expected at least one guarded step")
    first = _replacement(steps[0])
    prefix = LatticeMap.identity(first.source)
    reference = identity_matrix(first.source.rank)
    guards = []
    for step in steps:
        e = _replacement(step)
        if prefix.target != e.source:
            raise ValueError("Incompatible intermediate typed lattice")
        if isinstance(step, OrderedKernelCertificate):
            guards.append(prefix.then(step.later))
            reference = matmul(step.reference, reference)
        elif type(step) is BlockGuardWitness:
            guards.append(prefix.then(step.detector))
            reference = matmul(step.reference, reference)
        else:
            reference = matmul(e.matrix, reference)
        prefix = prefix.then(e)
    return reference, prefix, tuple(guards)


@dataclass(frozen=True)
class GuardedComposition:
    """Reference and replacement agree on the intersection of pulled-back kernels.

    The stored guards are sufficient, not necessarily the largest equality
    domain of the two final matrices. No ambient equality is asserted.
    """

    steps: tuple
    reference: tuple
    replacement: LatticeMap
    guards: tuple

    def verify(self):
        try:
            if (not isinstance(self.replacement, LatticeMap)
                    or type(self.reference) is not tuple
                    or any(type(row) is not tuple for row in self.reference)):
                return False
            # Python numeric equality alone accepts floats and bools equal
            # to Fractions. Validate the stored matrix before replay.
            reference = exact_matrix(self.reference, self.replacement.target.rank,
                                     self.replacement.source.rank)
            return _compose(self.steps) == (reference, self.replacement,
                                            self.guards)
        except (ValueError, TypeError, AttributeError, IndexError,
                ArithmeticError, NotImplementedError):
            return False

    @property
    def kernel_dimension(self):
        """Rational dimension of the common guard, including zero and full rank."""
        if not self.verify():
            raise ValueError("Invalid guarded composition")
        rows = [row for guard in self.guards for row in guard.matrix]
        return self.replacement.source.rank - Matrix(rows).rank()

    def allows(self, entry):
        """Does the entire image of a supplied integral entry map satisfy all guards?

        The entry need not be injective, isometric, primitive or onto the
        common kernel. Its actual typed target must equal the input lattice.
        """
        return (self.verify() and isinstance(entry, LatticeMap)
                and entry.target == self.replacement.source
                and all(x == 0 for g in self.guards
                        for row in entry.then(g).matrix for x in row))

    def restricted_map(self, entry):
        if not self.allows(entry):
            raise ValueError("Entry map does not satisfy the composed guard")
        result = LatticeMap(entry.source, self.replacement.target,
                            matmul(self.reference, entry.matrix))
        if result != entry.then(self.replacement):
            raise ArithmeticError("Restricted equality replay failed")
        return result

    def restricted_expressions(self, entry):
        """Return parallel integral expressions only after explicit restriction."""
        result = self.restricted_map(entry)
        expression = atom("entry", entry)
        for i, step in enumerate(self.steps):
            expression = expression.then(atom(f"step{i}", _replacement(step)))
        direct = atom("restricted-reference", result)
        if not prove_equal(expression, direct):
            raise ArithmeticError("Restricted symbolic equality failed")
        return expression, direct


def compose_guarded(*steps):
    """Compose integral maps and certified ordered-kernel or block guards.

    For each guarded step pull its detector back through the preceding
    replacement prefix. Induction on the ordered steps gives agreement
    of reference and replacement on the intersection of these kernels.
    """
    reference, replacement, guards = _compose(steps)
    return GuardedComposition(steps, reference, replacement, guards)


def worked_example():
    c = ordered_example()
    p = Lattice("P", ((4, 0), (0, 1)))
    swap = LatticeMap(p, c.replacement.source, ((0, 1), (1, 0)))
    entry = LatticeMap(Lattice("W", ((1,),)), p, ((0,), (1,)))
    return compose_guarded(swap, c), entry


def main():
    from .transformation_egraph import TransformationEGraph
    from .transformations import TransformationDiagram
    c, entry = worked_example()
    expression, direct = c.restricted_expressions(entry)
    graph = TransformationEGraph()
    graph.rewrite("guarded explicit restriction", expression, direct)
    prefix = entry.then(c.steps[0])
    d = TransformationDiagram((prefix, c.steps[1].replacement,
                               c.restricted_map(entry)))
    C, I = d.C, d.I
    expanded = C("W")*C("L")*C("T") + C("W")*C("T")
    compact = C("W")*(C("L")+I)*C("T")
    print("Pulled-back guard:", c.guards[0].matrix)
    print("Kernel dimension:", c.kernel_dimension)
    print("Restricted map:", c.restricted_map(entry).matrix)
    print("Checked symbolic equality:", all(w.verify() for w in graph.witnesses))
    print("Checked category rewrite:", d.verify_rewrite(expanded, compact))


if __name__ == "__main__":
    main()
