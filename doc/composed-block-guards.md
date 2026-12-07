# CXXXIX — Maximal whole-block domains of composed guards

CXXX combines guarded transformations by pulling each detector back
through the preceding replacement maps. CXXXVIII supplies a second
kind of guard: the complementary projection of a union of orthogonal
canonical quotient blocks. Both certificate kinds now participate in
the same typed composition, along with ordinary integral maps.

Let the replacement prefix before step i be P_i, and the detector
of that step be B_i. Stack the rows of the pulled-back matrices
B_i P_i into a single matrix D. The sufficient agreement domain is
its integral kernel. For each whole source slope block with coordinate
inclusion J_k, retain it exactly when D J_k is zero.

This is necessary and sufficient for the *whole block* to be contained
in the kernel: each integral generator must be annihilated, and
linearity then annihilates every integral combination. The union of
all passing blocks is itself admissible. It is the unique greatest
union of whole blocks in this supplied chart, also maximizing rank
and both positive moment shares among those unions. This is not a
claim that the union spans the entire kernel. It does not impose
a new rank, injection, norm or index budget on the final map.

[Lean](../lean/LatticeConcentration.lean) models the finite row
annihilation implication and maximality under supplied block membership.
The earlier guarded composition proof supplies the conditional
composition model. Neither proof verifies Python execution or infers
the source's canonical quotient blocks.

Use a diagonal source with squared lengths (1,1,4,9). The first two
axes form one tied slope block. The composed pulled-back rows are
(0,0,0,1), (1,1,0,0), (0,0,0,2). Only the weight-four block passes.
The common kernel additionally contains (1,-1,0,0), which cannot
justify retaining the whole tied block. Thus the rank of the whole
block domain is one while the actual common kernel has dimension two.

```pycon
>>> from lattice_filtration_equations.composed_block_guards import worked_example, maximal_block_domain
>>> c = worked_example()
>>> d = maximal_block_domain(c)
>>> d.verify(), d.blocks, d.rank, c.kernel_dimension
(True, (1,), 1, 2)
>>> str(d.mean_share), str(d.variance_share)
('4/15', '16/99')

```

The Python certificate reconstructs all pulled-back rows, checks the
source orthogonal profile, scans every block, and independently checks
the actual restricted integral equality. Tests exhaust all block
subsets in the fixture, check a mixed vector, and exercise empty and
full domains. No ambient equality or optimal unrestricted sublattice
claim is made. The runnable module also checks the symbolic and
category-equation identities after restriction.

Run `python -m lattice_filtration_equations.composed_block_guards`.

**Python example source:** [`composed_block_guards.py`](../src/lattice_filtration_equations/composed_block_guards.py)
