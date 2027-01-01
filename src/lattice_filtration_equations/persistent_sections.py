"""CCXXIX. Refine proposed cuts using exact projected small-rank solvers.

Run with python -m lattice_filtration_equations.persistent_sections.
"""
from .block_flag_control import _data
from .crystal_filtration import canonical_small_filtration
from .dual_examples import inverse, restricted_gram
from .filtration import canonical_filtration
from .general_flag_control import GeneralFlagGeometry, certify_general_flag
from .persistence import stage_persistence
from .transformations import Lattice


def _lift(rows, coefficients):
    """Integral combinations of basis rows, never orthogonal lifts."""
    return tuple(
        tuple(sum(c * x for c, x in zip(vector, column)) for column in zip(*rows))
        for vector in coefficients
    )


def refine_small_sections(lattice, adapted_rows, ranks, *, max_candidates=100_000,
                          max_entries=4096) -> GeneralFlagGeometry:
    """Discover the canonical refinement of given spans, or raise on failure.

    The rows must be an integral unimodular basis in the *new* lattice.
    Give prefix ranks including zero and the whole rank. The current
    verifier supports total rank 1 to 8. Each gap must have width at most
    three for discovery. max_candidates applies to each local search and
    separately to the final verifier. Budget exhaustion is inconclusive.

    The final geometric check rejects a cut that is not a canonical span.
    Proving its relationship to an earlier lattice is a separate step.
    """
    rows, cuts, blocks = _data(lattice, adapted_rows, ranks, general=True)
    if any(block.rank > 3 for block in blocks):
        raise NotImplementedError("Each projected section must have rank at most three")
    basis = []
    vertices = [0]
    for a, b, block in zip(cuts, cuts[1:], blocks):
        local = canonical_small_filtration(block.gram, max_candidates=max_candidates)
        # Its full basis is adapted to every prefix in this block.
        basis.extend(_lift(rows[a:b], local.stages[-1].basis))
        vertices.extend(a + rank for rank in local.vertices[1:])
    return certify_general_flag(lattice, tuple(basis), tuple(vertices),
                                max_candidates=max_candidates, max_entries=max_entries)


def worked_example():
    """Two independent index-two changes with a nontrivial lift."""
    gram = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 16, 0), (0, 0, 0, 16))
    old = canonical_filtration(gram)
    proof = stage_persistence(old, modulus=2)
    # Rows of a basis of N in the original coordinates of M.
    change = ((2, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (0, 0, 0, 2))
    if any((2 * x).denominator != 1 for row in inverse(change) for x in row):
        raise ArithmeticError("The inclusion does not contain 2M")
    if proof.guaranteed_ranks != (2,) or not proof.verify(old, modulus=2):
        raise ArithmeticError("The old plane was not certified")
    # Triangular rows make the prefix the full section at the old plane.
    new = Lattice("N", restricted_gram(gram, change))
    units = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    result = refine_small_sections(new, units, (0, *proof.guaranteed_ranks, 4))
    if not result.verify():
        raise ArithmeticError("Reconstructed flag failed verification")
    return proof, result, _lift(change, result.basis)


if __name__ == "__main__":
    proof, result, lifts = worked_example()
    print("Projected ranks", proof.block_ranks)
    print("Canonical ranks", result.ranks)
    print("Adapted rows in M", lifts)
