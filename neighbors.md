# Research neighbors

This is an annotated reading list, not a claim of priority or a list of
results we have reproduced. It separates sources the project reconstructs,
standard tools it relies on, and neighboring approaches that ask a
different question.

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

## Contact graphs and canonical filtrations

[Chapter CLXXXVII](doc/contact-graphs.md) compares contact relations
on finite marked shells with the canonical stages of their parents.

- S. Chung, W. Du and W. J. Wesley, [Autonomous Mathematical Discovery
  in an Open-World Multi-Agent Environment](https://arxiv.org/abs/2608.23691v2),
  §6.3, and the [pinned verification notebook and coordinates](https://github.com/dualverse-ai/station_data_v2/tree/606e325fa7b0f408adbf2ae4df6d58c257acf7b2/artifacts/kissing_number).
  The authors report all three contact counts. Proposition 5.2 of the
  [verification companion](https://dualverse.ai/station/math/kissing-number-dimension-11/)
  gives the integral lift of Construction 3. The chapter compares all
  three difference lattices and deforms their trace metrics.
- F. Bianchi, Y. Kwon, A. Pappu and J. Zou, [Harnessing the Collective
  Intelligence of AI Agents in the Wild for New Discoveries](https://arxiv.org/abs/2606.10402).
  The first configuration was also found on EinsteinArena.
- R. Coulangeon and G. Nebe, [Slopes of Hermitian lattices, tensor product
  and group actions](https://arxiv.org/pdf/1806.04984#page=6), Theorem 1.5.
  Invariance of the canonical filtration and the criterion by semistable
  quotients give the passage from the finite arithmetic to the claimed flags.

## Stationary coincidences on the divisibility graph

The [paper and proof guide](paper/divisibility-walk/README.md) and
[executable construction](doc/divisibility-walk.md) study two independent
walkers conditioned to coincide at a single observation time.

- S. M. Shekatkar, C. Bhagwat and G. Ambika,
  [Divisibility patterns of natural numbers on a complex network](https://doi.org/10.1038/srep14280)
  (2015), study the same undirected graph. All proper multiples are
  included, even if an intermediate divisor exists.
- R. Abiya and G. Ambika,
  [Patterns of primes and composites on divisibility graph](https://arxiv.org/abs/2010.12153)
  (2020), describe the degree patterns underlying the dips at primes.
  The graph, degree formula and prime effect have antecedents.
- E. Seabrook and L. Wiskott,
  [A Tutorial on the Spectral Theory of Markov Chains](https://doi.org/10.1162/neco_a_01611)
  (2023), give context for the stationary law. Conditioning independent
  draws raises degree weights to a power. First encounters require
  additional information about paths.
- S. W. Golomb,
  [A class of probability distributions on the integers](https://doi.org/10.1016/0022-314X%2870%2990018-1)
  (1970), treats the classical zeta distribution. Under that law the
  prime tests are independent and the probability of avoiding every
  prime gives Euler's product.
- C. Jia and A. Sankaranarayanan,
  [The mean square of the divisor function](https://doi.org/10.4064/aa164-2-7)
  (2014), study the cubic polynomial in the summatory squared divisor
  count. Only the leading two coefficients are needed here. The draft
  derives them by elementary hyperbola sums.
- Z. Kabluchko and A. Marynych,
  [Divisibility properties of polynomial expressions of random integers](https://arxiv.org/abs/2311.05369)
  (2023), use compatible residues in probabilistic number theory.
  The draft recovers residues of a deterministic cutoff from the
  scaled discrepancy for three or more walkers.

The [equation minimization study](doc/divisibility-minimum.md) uses
standard covering methods on the two copies of the vertex set indexing
the rows and columns of the connection matrix.

- D. O. Theis, [On some lower bounds on the number of bicliques needed to cover a bipartite graph](https://arxiv.org/abs/0708.1174),
  provides background for incompatible edges and covering lower bounds.
- S. Iván, Á. D. Lelkes, J. Nagy-György, B. Szörényi and G. Turán,
  [Biclique coverings, rectifier networks and the cost of epsilon-removal](https://arxiv.org/abs/1406.0017),
  study covers weighted by the sizes of their sides. The expression
  metric here also charges operations and restores both exposed port sets.
- D. Chistikov, S. Iván, A. Lubiw and J. Shallit,
  [Fractional coverings, greedy coverings, and rectifier networks](https://arxiv.org/abs/1509.07588),
  give context for the edge prices used as a lower-bound certificate.
  The finite certificate in this repository uses integer arithmetic.

The questions for review concern the finite discrepancy, the covariance
of fixed prime tests, and the set of possible higher-walker limits. The
canonical filtration above groups labels of equal degree. Intersections
with the labelled sublattices of multiples supply the missing information.
This comparison establishes no priority and uses only the convergent
zeta series. The [preliminary record](paper/divisibility-walk/preliminary.md)
and [standalone replay](verify_divisibility_walk.py) give finite checks.

## Recognizing the sieve

[Chapter CLXXXV](doc/sieve-walk.md) fixes the twelve labeled degrees and
compares the corresponding canonical filtration, minimum product counts
and return probabilities. The [356 representatives](doc/data/sieve-census.csv)
and [independent checks](verify_sieve_walk.py) concern this finite family.

- Emily Riehl, [Yoneda embedding, Corollary 3.15](https://math.jhu.edu/~eriehl/survey.pdf).
  Full faithfulness specializes to containment of the filters of multiples.
- [Liftings and extensions in a quantaloid, page 8](https://www-lmpa.univ-littoral.fr/~stubbe/PDF/PGModulesSLHomeos.pdf).
  These right adjoints motivate the two successive bounds on a middle
  factor using [categorical residuation](doc/residuation.md).
- Michael D. Barrus, [On 2-switches and isomorphism classes](https://arxiv.org/abs/1110.4977).
  A switch preserves every labeled degree. Here the two examples change
  the minimum number of products for a graph with that same degree vector.
- The [biclique cover references above](#stationary-coincidences-on-the-divisibility-graph)
  give context for the covering certificates. [Chapter CLXXXIV](doc/walker-zeta.md)
  supplies the walk determinant and the relation between traces and returns.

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
  work.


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
