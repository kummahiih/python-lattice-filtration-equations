# CLI — Exact optimization of general prescribed canonical flags

[Paper roadmap](arithmetic-flag-control-roadmap.md) · [Block theorem](block-flag-control.md) · [Stability decision](stability-certificates.md)

CXLIX proved the greedy block theorem and cross-block counting
identity. CL proved arbitrary-rank existence and supplied a complete
bounded semistability decision. This chapter combines them without
changing the existing rank-one/two public API.

## 1. General algorithm and proof of optimality

Fix a positive-rank Euclidean lattice L, a prescribed rational
flag, and an integral adapted basis of L. The prescribed stage
ranks are s_0 = 0, ..., s_l = n, with positive widths r_i.
Let Q_i denote the projected Gram of the i-th quotient, and
D_i its determinant.

For every block index q, define S_i(q) to be the number of
index-q column Hermite bases of the projected lattice whose
Gram is semistable. For width one this is always one, for width
two use CXLVIII's exact planar reduction, and for larger widths
enumerate all column HNFs and apply the complete CL stability test.
An admissible q is precisely one with positive S_i(q).

The block theorem shows that the normalized squared quotient
covolume comparison for adjacent indices p,q is

```math
(p^2D_i)^{r_{i+1}}\lt(q^2D_{i+1})^{r_i}.
```

Use the smallest admissible first index and successively the
smallest admissible next index satisfying this comparison. The
strict volume threshold is found by integer binary search,
then successive integer indices are tested for semistability.
The existence theorem gives arbitrarily large admissible
indices in each fixed block. Thus the abstract procedure
terminates without artificial bounds. Its greedy indices are
componentwise no larger than any feasible sequence, by CXLIX.

The index of a realizing sublattice is the product of its
diagonal block indices, so the first feasible greedy tuple
is globally minimizing. If an imposed total-index bound is
exhausted after exact exclusion of all required smaller indices,
there is no realization within that bound. The implementation
reports failure, rather than a global nonexistence conclusion.

A complete exact count is required even at the winning index:
returning after finding the first semistable block would certify
existence but not the number of minimizers. For a fixed admissible
tuple q, the number of realizing full HNFs is

```math
\prod_{i=1}^{l} S_i(q_i)q_i^{n-s_i}.
```

The fixed-index algorithm sums these weights over ordered
factorizations of the prescribed index satisfying the strict
slope comparisons. In particular at the minimum index only
the greedy tuple contributes.

## 2. Bounded exact implementation

The general entry points are:

- control_general_flag: global optimum, if the search completes;
- general_count_at_index: exact number of realizing sublattices
  at the requested index, if the search completes;
- certify_general_flag: check an actual supplied flag in a given
  lattice without searching for an arithmetic restriction;
- controlled_general_agreement: realize the optimum inside a
  certified agreement kernel and at the same ambient index.

The CXLIX rank-one/two public functions retain their original
scope and share the greedy recurrence and fixed-index count
recursion with the new entry points. Higher-rank block HNFs
are streamed using a recursive buffer; no list of all HNFs
or all possible shear residues is constructed in advance.

The candidate budget includes block-index/cache work,
visited HNFs and reserved exterior boxes used by CL. The
compound-entry budget applies per exterior Gram. Exact
arithmetic and integer powers are used throughout. The
existing maximum supported rank is eight; default budgets
do not necessarily permit the largest exterior grades even
at this rank. Search and final geometric verification each
have their own supplied budget, and certificate verification
replays both phases. These are resource caps, not a practical
complexity bound or a polynomial-time claim.

When the complete stability decision exceeds its budget,
the exception propagates, rather than silently counting
the candidate as unstable. Neither a failed sufficient
root-lattice certificate nor exhausted computational resources
constitutes a proof of instability. The current general optimizer
does not use a sufficient certificate to filter out candidates.

The resulting record checks the actual integral isometric
inclusion, determinant index identity, block indices and counts,
and the actual projected quotient determinants and semistability
of the returned flag. The final flag is certified in its own
basis, not just by comparing its slopes with abstract predictions.
The dual certificate checks the reversed annihilator flag in
the actual dual superlattice and reciprocal quotient determinants.

## 3. A rank-three block with nonmonotone semistable counts

Consider the projected Gram diag(1,1,2). Its numbers of
semistable sublattices at indices 1,2,3,4 are 0,2,0,1,
respectively. The admissibility set is not monotone in
the index, even though the volume threshold is monotone.
In particular binary search on semistability itself would
be invalid. At index two the two semistable HNFs are

```math
\begin{pmatrix}2&1&0\cr0&1&0\cr0&0&1\end{pmatrix},
\qquad
\begin{pmatrix}2&1&1\cr0&1&0\cr0&0&1\end{pmatrix}.
```

The independent test enumerates every HNF at indices one
through four and uses the complete rank-three criterion:
test lines in both the lattice and its dual. Primitive
hyperplanes correspond to dual primitive lines, with
reciprocal normalized covolume comparisons. This control
does not use the exterior-wedge decision implemented in CL.

```pycon
>>> from lattice_filtration_equations.general_flag_control import general_count_at_index, control_general_flag
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.coupled_examples import units
>>> l = Lattice("three",((1,0,0),(0,1,0),(0,0,2)))
>>> [general_count_at_index(l,units(3),(0,3),m) for m in range(1,5)]
[0, 2, 0, 1]
>>> c = control_general_flag(l,units(3),(0,3))
>>> c.verify(), c.index, c.minimum_count
(True, 2, 2)

```

## 4. A mixed flag with a higher-rank quotient

Use Gram diag(1,1,2,1) and prescribed ranks 0,3,4.
The first block's minimum semistable index is two as above.
Its squared covolume becomes 8, hence normalized squared
covolume is 2. The last line has ambient squared length 1,
so its least multiplier is two, giving squared length 4.
The optimal block tuple is (2,2), total index 4.
The two first-block HNFs have two choices each for the
cross-block column (product of their row moduli), giving
exactly four global minimizers.

```pycon
>>> from lattice_filtration_equations.general_flag_control import worked_example
>>> c = worked_example()
>>> c.verify(), c.block_indices, c.block_counts, c.index, c.minimum_count
(True, (2, 2), (2, 1), 4, 4)
>>> [general_count_at_index(c.lattice,c.basis,c.ranks,m) for m in range(1,5)]
[0, 0, 0, 4]
>>> j,f = c.dual_certificate()
>>> j.is_isometric_embedding, f.verify(), f.ranks
(True, True, (0, 1, 4))

```

The independent tests enumerate full rank-four HNFs, including
cross-block residues, compute actual Schur complements, and use
direct primal and dual line tests for the rank-three quotient.
They also verify a changed adapted integral chart and compare
the general API with the accepted rank-one/two optimizer.

For a rank-four block, CL's middle-rank obstruction cannot be
certified by lines and dual lines alone. The tests pass that
example through the general index-one counting and geometry
APIs and require rejection of the proposed single-block flag.

## 5. Realization within an agreement domain

The congruence realization of CXLIX is unchanged. Pull the
rational membership tests for the winning integral basis P
back through the full unimodular chart of the saturated
agreement kernel, and clear each denominator. The kernel
and ambient restriction have equal finite index by the
split chart. No lower-index ambient restriction can realize
the flag because its quotient contains the kernel quotient.

```pycon
>>> from lattice_filtration_equations.agreement_filtration import reversal_example
>>> from lattice_filtration_equations.general_flag_control import controlled_general_agreement
>>> d = reversal_example((1,1,2,1,9),(0,0,0,0,1))
>>> b = tuple(d.kernel.coordinates(v) for v in units(5)[:4])
>>> c,a = controlled_general_agreement(d,b,(0,3,4))
>>> c.verify() and a.verify(), a.indices
(True, (4, 4, 4))

```

The actual restricted symbolic and category equations are
also checked. This does not claim optimality of the image
index or norm of the restricted transformation.

## 6. Paper and proof scope

The central mathematical theorem now has a bounded executable
counterpart for all prescribed block widths within the stated
rank and resource scope. The mathematical theorem itself is
not rank-limited. No new dependencies are introduced.

This increment deliberately leaves the separate Lean
formalization workstream unchanged. The existing Lean
arithmetic principles are supporting lemmas, not a formal
proof of the full geometric theorem or the Python algorithm.
The proposed manuscript should state this distinction even
when all existing Lean and Python CI checks pass.

Next: consolidate the paper's theorem statements and proofs,
perform a more targeted prior-work audit of prescribed
Harder–Narasimhan type/flag realization by finite-index
sublattices and minimum-index inverse problems, and build
a standalone reproducibility verifier before submission.

Run `python -m lattice_filtration_equations.general_flag_control`.

**Python source:** [general_flag_control.py](../src/lattice_filtration_equations/general_flag_control.py)
