# Research neighbors

This is an annotated reading list, not a claim of priority or a list of
results we have reproduced. It separates sources the project reconstructs,
standard tools it relies on, and neighboring approaches that ask a
different question.

## Description length, definitions, and proof reuse

- Jorma Rissanen, [Modeling by shortest data description](https://doi.org/10.1016/0005-1098%2878%2990005-5),
  and Peter Grünwald, [A tutorial introduction to the minimum description length principle](https://arxiv.org/abs/math/0406077).
  These give the MDL background. Our protocol is MDL-inspired: hold the
  mathematical obligations and code fixed and compare the total bits for
  candidate definitions, their supporting rules, and the proofs that use
  them. It is not a statistical MDL optimality theorem or an estimate of
  Kolmogorov complexity.
- Jacques Carette, [Understanding Expression Simplification](https://www.cas.mcmaster.ca/~carette/publications/simplification.pdf).
  An especially close precedent for the accounting: Carette charges both
  an expression and the theory supporting it, to compare equivalent
  expressions in computer algebra. Here the units compared are complete
  corpora of matched mathematical deductions, with the supporting
  definition/rule package paid once and the uses measured together.
- Stephen Cook and Robert Reckhow, [The Relative Efficiency of
  Propositional Proof Systems](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf).
  Extended Frege allows fresh symbols as formula abbreviations. This is
  prior work on how adding abbreviations can change proof length; it is
  not a measured ranking of alternative definitions in lattice proofs.
- Vitaly Aksenov, Eve Bodnia, Michael H. Freedman and Michael Mulligan,
  [Compression is all you need: Modeling Mathematics](https://arxiv.org/abs/2603.20396).
  Definitions and theorems act as macros; the paper measures wrapped
  and expanded lengths in Mathlib. The comparison here holds target
  judgments fixed, writes competing presentations, and charges the
  candidate notation and rules as well as the proof using them.
- Kevin Ellis and coauthors, [DreamCoder](https://people.csail.mit.edu/asolar/papers/EllisWNSMHCST21.pdf),
  and David Cao and coauthors, [babble](https://arxiv.org/abs/2212.04596).
  Both learn reusable abstractions across a program corpus; babble uses
  e-graphs to represent alternative expressions. This is neighboring
  work on making a library pay for its uses. Our comparison is between
  worked mathematical presentations, with equal obligations and
  separately checked certificates, not automated program-library induction.

Start with the [corpus manifest](doc/mdl-corpus-manifest.md) for what is
charged and the [comparison chart](research/mdl/category-v2/PILOT-RESULTS.md)
for the current results. Corpus D separately measures how many entries
the reference methods demand; bit length is not running time or human effort.

## Lattice filtration and the pinned source

- Anthropic, [Galactic quasi-polynomial quantum algorithms for integral
  and module lattices, Paper 1](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf),
  with its [pinned Lean tree](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices).
  This is the source for selected canonical filtrations, determinant
  inequalities, tensor and Weyl filtrations, weighted flags and maximal
  slopes in A–C. The [proof index](doc/source-proof-index.md) distinguishes
  source proofs, reconstructions, exact fixtures and local Lean checks.
  The project does not implement the source paper's operational results.
- Daniel Grayson, [Reduction theory using semistability](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf).
  The canonical filtration and finiteness of bounded-volume
  sublattices are prior mathematical ingredients. The
  [finiteness translation](doc/slope-finiteness-translation.md) explains
  the relationship between the cited finiteness proof, the local
  normalization and the upstream Lean proof.
- Thomas Rothvoss, [The Subspace Flatness Conjecture](https://epubs.siam.org/doi/full/10.1137/25M1795546).
  A neighboring use of canonical filtration and lattice geometry, not
  a source for the definition-ranking metric.

## Graph expressions, composition, and lazy evaluation

- The project's [pinned python-category-equations dependency](https://github.com/kummahiih/python-category-equations/tree/77fe468c8b05159eb74de25540d649afc9f26395)
  defines the concrete connector and operator semantics. The
  [foundations notes](doc/categorical-foundations.md) distinguish
  graph equality from equality as open terms and from equality of
  actual typed maps.
- Andrey Mokhov, [Algebraic Graphs with Class](https://doi.org/10.1145/3122955.3122956).
  A related graph-expression algebra using overlay and connection.
  Its connection semantics should not be silently identified with
  the project connector; for example, the treatments of chains and
  cross edges need not coincide.
- Brendan Fong, [Decorated Cospans](https://arxiv.org/abs/1502.00872).
  Pushout composition gives a different compositional graph
  construction. The [completion notes](doc/categorical-completion.md)
  relate it to the explicit boundary completion used here without
  identifying pushouts with cross-port products.
- Brendan Fong and David Spivak, [Seven Sketches in Compositionality](https://arxiv.org/abs/1803.05316),
  especially Chapter 2, gives ordered algebra and monoidal
  background. The project does not assume its connector order is
  symmetric. The [Karoubi envelope reference](https://ncatlab.org/nlab/show/Karoubi%20envelope)
  provides background for splitting idempotents.
- Isar Stubbe, [Categorical structures enriched in a quantaloid](https://arxiv.org/abs/math/0409473),
  and [Diagonals between Q-distributors](https://www.sciencedirect.com/science/article/abs/pii/S0165011420303997)
  are neighboring enrichment and residual constructions. See the
  local [enrichment notes](doc/hom-enrichment.md) and
  [residuation notes](doc/residuation.md) for the concrete finite cases.
  The [formal Birkhoff representation theorem](https://isa-afp.org/entries/Birkhoff_Finite_Distributive_Lattices.html)
  is the general background for the finite ideal representation in
  the enrichment notes.
- Timothy Davis's [SuiteSparse:GraphBLAS notes](https://graphblas.org/GraphBLAS-Pointers/Slides/CSE21_Davis.pdf#page=13)
  describe nonblocking graph operations that can avoid materializing
  intermediate matrices. Philipp Herholz and coauthors,
  [Sparsity-Specific Code Optimization using Expression Trees](https://dl.acm.org/doi/10.1145/3520484),
  use deferred expression trees and shared computation in sparse
  numerical code. They establish neighboring ways to postpone matrix
  work, not a description-length result for the project's proofs.
  [Corpus D](research/mdl/corpus-d/PROTOCOL.md) lets both graph and
  ordinary block presentations stay factored and measures expansion
  separately from encoded length.

Repository-maintenance links are kept where they are used:
[dependency/advisory sources](doc/vulnerability-assessment.md),
[Lean scope and references](lean/README.md), and
[Markdown rendering conventions](AGENTS.md#markdown-mathematics).

## Anthropic — four papers on lattices and lattice-based cryptography

Collection date: November 30, 2026 (supplied bibliography). The pinned
[research overview](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/README.md)
and [printed-number index](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/docs/INDEX.md)
identify the four papers and corresponding formal statements. The
[current overview](https://github.com/anthropics/formal-math/blob/main/lattices/README.md)
and [full Lean 4 repository](https://github.com/anthropics/formal-math/tree/main/lattices)
are also available. Keep mathematical references pinned in implementation.

1. [Galactic quasi-polynomial quantum algorithms for integral and module lattices](https://github.com/anthropics/formal-math/blob/main/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf).
   [Pinned statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P01.lean).
   The earlier selective geometry salvage is complete.
2. [Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP](https://github.com/anthropics/formal-math/blob/main/lattices/papers/02-search-svp-to-sis-and-lwe.pdf).
   [Pinned statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P02.lean).
   Candidate reading: definitions of minima filtration and classical basis/quotient geometry.
3. [A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates](https://github.com/anthropics/formal-math/blob/main/lattices/papers/03-converse-of-the-dual-attack.pdf).
   [Pinned statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P03.lean).
   Candidate reading: reused minima and quotient definitions, standalone dual geometry.
4. [Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE in dimension kn with exponential modulus](https://github.com/anthropics/formal-math/blob/main/lattices/papers/04-pke-from-gapsvp-classical.pdf).
   [Pinned statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P04.lean).
   Candidate reading: normalized determinants and orthogonal duality.

The pinned overview explicitly describes the results as asymptotic and
not practical for ML-KEM/ML-DSA parameter sets. Its
[departures ledger](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/docs/departures.md)
records differences between printed and formal statements. This library
does not reproduce the reduction algorithms or claim cryptographic
consequences. The new [dated selective salvage checklist](doc/four-paper-geometry-salvage-2026-12-05.md)
tracks classical mathematical reuse, with source locators, scope and
verification gates. PDF bodies were not independently inspected in this
bibliographic update.

## Alpöge / Claude / Anthropic — GRH and arithmetic lattices

- Levent Alpöge, with Claude, [original proof remarks](https://alpo.ge/remark.pdf);
  Leonard Sernau and colleagues at Anthropic, [Lean 4 GRH research artifact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md)
  (pinned revision [72fead102f66](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)).
  The repository reports proofs of RH and GRH for Dirichlet L-functions
  in Mathlib and independent machine checks. Its README says that the
  complete proof has not been read through by a mathematician and no
  paper accompanies this shorter version. We have inspected selected
  source statements, not rebuilt or independently verified the proof.
  See the [reading guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md) and [theorem index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/INDEX.md).
- [Heights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L40-L75)
  defines `HeightLe` and proves the rational product formula
  (`log_product_formula`). Start here with exact rational arithmetic.
- [TwistedLattice.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean)
  defines `Carries`, `TwistedLattice`, `integralVectors`, `IndexLe`
  and `CovolumeLe`; it bounds Gram determinants via local integrality
  and combines index, covolume and height in `covolume_add_index_nonneg`.
  The source uses log bounds on **squared** covolumes in `CovolumeLe`.
  Compare our [degree laws](doc/degree-laws-translation.md),
  [normalized covolume](doc/normalized-covolume-translation.md) and
  [module intersections](doc/module-intersection-determinant.md) before adding APIs.
- [LongForms.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L213-L217)
  and [MainInequality.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L86-L90)
  show where these estimates enter the automorphic argument. They are
  reading context, not local implementation targets.

The [easy-first GRH geometry salvage plan](doc/grh-geometry-salvage-2026-12-06.md)
starts with rational product formula and denominator/index examples,
then Gram bounds, finite twists, and a one-place determinant certificate.
It is separate from the four cryptographic papers. No RH/GRH result,
automorphic lift, full height formalization or general Harder–Narasimhan
construction is claimed as reproduced here. Specific slope-related source
claims beyond the inspected files require their own pinned declaration audit.
