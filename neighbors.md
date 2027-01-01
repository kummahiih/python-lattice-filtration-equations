# Research neighbors

This is an annotated reading list, not a claim of priority or a list of
results we have reproduced. It separates sources the project reconstructs,
standard tools it relies on, and neighboring approaches that ask a
different question.

[Arithmetic persistence](#arithmetic-persistence) · [Extremal shapes](#extremal-geometry-of-arithmetic-persistence) · [General theorems on recovery from observations](#recovering-a-filtration-from-observations) · [Excess entropy](#excess-entropy-and-observation-lattices) · [Neural network compression](#neural-network-compression)

The separate [OpenAI Math reading list](doc/openai-math-neighbors.md)
pairs individual manuscript passages with the lattice problems they
can address. Start with the [exact slope gap for a chain of index changes](doc/openai-math-neighbors.md#389-which-stages-survive-every-chain)
or the [rank of a membership matrix](doc/openai-math-neighbors.md#382-how-much-rank-crosses-a-cut).

## AI-assisted lattice research with Lean proofs

**24 December 2026.** [Coverage map, four runnable comparisons and priorities](doc/lean-lattice-coverage.md)
for ten recent works. The closest new connection to canonical filtrations
is a step in a packing proof. Gu takes the full lattice in each sum of
orthogonal subspaces. In the square lattice, adding the two diagonal
sections misses half the points. This is the same index correction that
appears in our [degree inequality](doc/slope-source-audit.md).

[CCXV](doc/full-sections.md) follows the missing cosets through a
shared axis. In [Gu’s index lemma](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/lean/SpherePack/SecSubmodAux2.lean#L85-L138)
the Gram determinant includes the square of a relative index.
[Regev and Stephens-Davidowitz, Lemma 2.4](https://par.nsf.gov/servlets/purl/10526531#page=12)
compare ordinary covolumes using the generated sum. Passing to the
full section accounts for the difference. The [local Lean proof](lean/README.md#ccxv--full-sections)
uses integral Hermite charts. The orthogonal projection estimate
remains a written argument here.

### Filtrations and arithmetic lattices

- Kevin M. Cooke, [Isometric log-unit lattices of totally real Gassmann fields](https://certxiv.org/abs/certxiv:2612.00117v2)
  (22 December, v2). Which maps on orthogonal blocks extend through the
  finite glue to the full lattice? The [Lean claim map](https://github.com/kmcooke22/Paper-B-Lean/blob/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7/CLAIMS.md)
  proves **at most 96** for the opening pair. The exact count has
  separate archived Lean evidence, not a result of that root.
  [CCXVI](doc/glue-extension.md#6-source-audit-and-scope) reads
  Theorems 4.1–4.2 and proves the general denominator-cleared
  quotient criterion locally. Compare [integral projectors](doc/joint-projectors.md).
- Alpöge, Anonymous and Claude, [Lean release](https://math.mit.edu/~drew/alpoge-anon-claude/release/),
  rewritten by Luke Sernau with Claude ([18 December](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16)).
  The local height pairing relates two filtrations by the changes in
  degree of their steps. See the [independent checks](https://math.mit.edu/~drew/abc-lean/)
  and [19 December exposition](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-theorems.pdf).
  Our [one-prime flags](doc/one-prime-flags.md) give finite index examples.
  [CCXVII](doc/local-degrees.md#7-source-audit-local-pairings-versus-finite-euclidean-flags)
  reads `shift_right` and `pair_sup_sub_pair_le` with their dependencies,
  proves the finite signed index and weighted homothety ledgers, and
  distinguishes the inherited Euclidean flag from real valued-order
  filtrations. No upstream cone or ultralimit theorem is re-proved.
- [Gustafson, Roth’s theorems over commutative rings, Theorem 1](https://doi.org/10.1016/0024-3795(79)90106-X)
  (1979) characterizes when a block above the diagonal can be removed
  by solving a matrix equation. [Fulton, Theorem 9](https://arxiv.org/pdf/math/9908012#page=11)
  discusses possible invariant factors over a principal ideal domain.
  [CCXVII §9](doc/shifted-sections.md) compares the whole Smith list
  with the lists of successive quotients along a fixed flag. The
  individual shifted sections locate the failed lifts. These comparisons
  concern arithmetic bases and do not determine canonical slopes.
- Willy Nilsson, [Two nonisomorphic totally real fields with isometric log-unit lattices](https://certxiv.org/abs/certxiv:2612.00070v2)
  (13 December, v2). The [two formal targets](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/89eecfe1581616e975f68ff172aeda472eaa7bec/ExplicitTarget.lean)
  separate a rational matrix of order three from the proof that it
  carries every log unit onto the other lattice. Our
  [matrix check](doc/lean-lattice-coverage.md#an-isometry-and-its-integral-numerator)
  stops at the first target.
- Chen and Yuan ([21 November, §§1.5–1.6](https://arxiv.org/pdf/2611.28474v1#page=8))
  describe the AI-assisted formalization of the
  [tensor filtration theorem](#tensor-products-of-lattices-and-their-filtrations).
  The local test shows how two pairs with equal slope contribute one jump.

### Packing, covering and quantization

- Qiyuan Gu, [Lattice sphere packings in high dimensions](https://hexagonmath.org/pdf/2612.02192v5)
  (v5, [23 December Lean revision](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/lean/SpherePack/Main.lean)).
  Start with [submodularity for lattice sections](doc/lean-lattice-coverage.md#full-sections-and-index).
- Jordan D. Endres, [Lattice and periodic vector quantizers](https://doi.org/10.5281/zenodo.25552938)
  (23 December, v1.3.0) and [lattice covering and packing-covering records](https://doi.org/10.5281/zenodo.25109001)
  (12 December, v1.0.0). A periodic set can outperform a lattice for
  mean squared error. Covering asks about the worst error instead.
- Toru Tanaka, sponsor, [A strict asymptotic upper bound for unrestricted sphere packing](https://hexagonmath.org/2612.05232v1)
  (21 December). The proof includes nonperiodic sets. Our
  [periodic motifs](doc/crystal-operations.md) describe particular configurations.
- Kevin Li, [The sphere packing problem in dimension 4](https://hexagonmath.org/2612.02146v2)
  ([16 December Lean release](https://github.com/Felpix-Studios/sphere-packing/tree/7c17998e895690854512d486e44a824a00c4ee59/preprints/D4)).
  The density bound applies to all packings. Uniqueness concerns periodic
  maximizers. Our [four-vector witness](doc/record-grams.md#a-four-vector-witness)
  gives a Gram matrix for the attaining lattice.
- Peter Graham, [E6, E7, their duals and Λ23 are locally optimal lattice quantizers](https://hexagonmath.org/2612.00937v1)
  (9 December). The formal deformation criterion takes bounds on the
  moment as input. Our [orthogonal cell calculations](doc/quantization.md)
  cover a different class of cells.

### Planar Voronoi cells and projected quotients

[CCXVIII](doc/planar-voronoi.md) asks what changes when the same
projected lattices are joined by different integral lifts. Several
parts of the calculation have direct precedents.

- [Conway and Sloane, Theorems 2–3 and equation (5)](https://neilsloane.com/doc/fedorov.pdf#page=4)
  distinguish touching a bisector from supporting a facet. The latter
  requires a unique shortest pair in its class modulo twice the lattice.
  Their proof uses Selling's sum of weighted squared differences for
  an obtuse superbase. [Kurlin, Theorems 2.9 and 4.2](https://livrepository.liverpool.ac.uk/3166793/1/lattices2Dmaths.pdf#page=7)
  gives existence in the plane and classifies planar lattices up to
  isometry by the ordered square roots of the three conorms.
- [Clark and Jagy, Theorem 5.1(a)](https://www.impan.pl/shop/publication/transaction/download/product/82085#page=22)
  give the rectangular and hexagonal cases, with every vertex at
  covering distance. Their reduced binary form has nonnegative mixed
  coefficient twice the absolute Gram entry. Their squared distance
  is twice the form, so divide their squared radius by two here.
- [Conway and Sloane, Theorem 2, equations (14)–(15)](https://neilsloane.com/doc/Me82.pdf#page=3)
  give simplex volume and mean squared norm about the origin.
  [De Jong and Shokrieh, Example 8.3, pp. 1069–1070](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7D168E767FECB100AF1FCF3EA6EF81F9/S0008414X22000220a.pdf/tropical_moments_of_tropical_jacobians.pdf#page=25)
  give the planar mean explicitly. Their three positive parallel edge
  lengths are the conorms after a basis sign choice. Their tropical
  moment uses probability measure on the cell. For the dimensionless
  second moment divide it by twice the covolume.
- [Regev and Stephens-Davidowitz, Claim 2.6 and Corollary 2.9](https://arxiv.org/pdf/1611.05979#page=15)
  show why the product of projected quotient cells works as a fundamental
  body along any primitive filtration. The Voronoi cell minimizes every
  nondecreasing measurable radial cost integrated over such bodies.
  [Agrell and Allen, Lemma 6 and Theorem 7](https://arxiv.org/pdf/2202.09605#page=6)
  compare normalized moments by quantizing the quotient first. Zero
  off-diagonal block suffices for equality. For necessity one must allow
  integral changes of lifts. Adding one square basis vector to the other
  gives a nonzero block and preserves the square lattice.

The [coverage map](doc/lean-lattice-coverage.md) records the external
formal claims. These distinctions matter when comparing certificates.

- Li's [unit-ball convention](https://github.com/Felpix-Studios/sphere-packing/blob/7c17998e895690854512d486e44a824a00c4ee59/preprints/D4/lean/EndStatement.lean#L22-L65)
  puts contacts at distance two. [Proposition 2.1](https://github.com/Felpix-Studios/sphere-packing/blob/7c17998e895690854512d486e44a824a00c4ee59/preprints/D4/lean/PaperStatements.lean#L15-L61)
  bounds a weighted count that also includes more distant neighbors.
  Reproducing one contact shell checks neither that bound nor rigidity.
- Endres's [covering model](https://github.com/inSeas0n/lattice-covering-records/blob/f7f318e1eb2aafb28394758cc2976139ec451aa8/lean/LatticeCoverings/OpenCoverings.lean#L40-L65)
  adjoins a common fractional shift to the integer lattice.
  [Certificate soundness](https://github.com/inSeas0n/lattice-covering-records/blob/f7f318e1eb2aafb28394758cc2976139ec451aa8/lean/LatticeCoverings/OpenCoveringsBridge.lean#L2270-L2306)
  bounds every point after symmetry reduction. Attaining the bound
  requires separate evidence. His [quantizer comparison](https://github.com/inSeas0n/lattice-quantizer-records/blob/cbabae09c2312882bb87922d8059a2418b058e23/multishell_deeb/lean/LatticeQuantizer/D7PlusVsE7Dual.lean#L5418-L5452)
  combines an exact periodic moment with a lower bound for a specified
  lattice Gram matrix.
- Graham's [cone decomposition](https://github.com/6/clank-lab/blob/4cc20f6b812c3a610041fc13d5ffb25661a4fa5c/results/locally-optimal-lattice-quantizers/lean/LatticeQuantizer/ConeDecomp.lean#L319-L364)
  handles measure-zero overlaps. His [local optimality criterion](https://github.com/6/clank-lab/blob/4cc20f6b812c3a610041fc13d5ffb25661a4fa5c/results/locally-optimal-lattice-quantizers/lean/Challenge.lean#L81-L108)
  needs lattice symmetries with a two-dimensional commutant on
  symmetric operators and a strict moment bound. Computing a second
  moment alone supplies no such optimality proof.

This comparison uses the linked statements and selected proofs.
The external Lean projects were neither imported nor rebuilt here.

### Planar attachments

[CCXIX](doc/planar-attachment.md) holds a canonical plane and its
projected line fixed while varying the lift. The following comparisons
separate the underlying results from the calculations in that chapter.

- [Coulangeon and Nebe, Theorem 1.5](https://arxiv.org/pdf/1806.04984#page=5)
  state the Grayson–Stuhler filtration criterion and invariance.
  Specialize to the rational field with Euclidean metric. Taking logs
  preserves the strict order of the multiplicative slopes. The
  semistability check on each projected quotient is essential.
- [Regev and Stephens-Davidowitz, Claim 2.6, Lemma 2.8 and Corollary 2.9](https://arxiv.org/pdf/1611.05979#page=15)
  use primitive sections, fundamental bodies and volume-preserving
  reduction. [Agrell and Allen, Lemma 6 and Theorem 7](https://arxiv.org/pdf/2202.09605#page=6)
  bound the normalized moment of a block triangular generator by
  the product value. The comparison uses a successive quantizer
  and equal determinants. Our vertical integral evaluates the
  improvement for a line quotient under an explicit spacing test.
- [Clark and Jagy, Theorem 5.1(a)](https://www.impan.pl/shop/publication/transaction/download/product/82085#page=23)
  locate the deep vertices. [De Jong and Shokrieh, Example 8.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7D168E767FECB100AF1FCF3EA6EF81F9/S0008414X22000220a.pdf/tropical_moments_of_tropical_jacobians.pdf#page=25)
  supplies a check on the three-conorm input mean. See the
  [normalizations above](#planar-voronoi-cells-and-projected-quotients).
  [Conway and Sloane, Fig. 7 and classification table](https://neilsloane.com/doc/fedorov.pdf#page=17)
  give the five three-dimensional cell types. A type alone gives
  neither the metric moments nor the position of a marked plane.
- [Sloane and Beferull-Lozano, §§1–2](https://arxiv.org/pdf/math/0207147#page=5)
  intersect Voronoi tessellations for several quantizers and use
  simplex moments. Here the two tessellations are translates of
  one another. Each intersection specifies which two sites compete
  vertically. Its centroid is not the reconstruction point.
- [Agrell, Pook-Kolb and Allen, equation (6) and following discussion](https://arxiv.org/pdf/2312.00481#page=2)
  describe the group condition on cosets and more general gluing
  than dual-lattice glue. For a rational attachment the relevant
  common sublattice uses the first integral vertical multiple.
  [Pook-Kolb, Agrell and Allen, §III and Fig. 5](https://arxiv.org/pdf/2411.19250#page=5)
  track changes of Voronoi topology under parametric scaling.
  CCXIX varies a translation and certifies the entire triangular
  symmetry region using affine line intersections.

The exact slab criterion, the deficit estimates and the comparison
of triangular minimizers are derived in the chapter. This selected
review makes no historical novelty claim.


## Local-to-global obstructions in tensor filtrations and digital filter cascades

[Paper, Lean proofs and worked examples](paper/README.md#local-to-global-obstructions-in-tensor-filtrations-and-digital-filter-cascades) · [Survey and source locations](doc/local-to-global.md) · [Survey BibTeX](doc/local-to-global.bib)

A 4×4 order can work after every single deletion. A cascade can be
reordered separately at every prime. A two-input test can be realized
through any finite horizon. In each example the choices made locally
need not agree. The relevant comparison depends on what must agree.

| Question | Closest results | Chapter |
| --- | --- | --- |
| Can one choice of lengths realize all comparisons? | [Scott](https://doi.org/10.1016/0022-2496%2864%2990002-1) on finite inequalities and [Black and Sanyal, Theorem 5](https://arxiv.org/pdf/2207.12221#page=4) on coherent permutation paths for strict tableaux | [CCXI](doc/tensor-subgrids.md), [CCXII](doc/tensor-cancellation.md) |
| Can a sum of routes succeed when every path fails? | [Ghrist, Gould and Lopez, Example 3](https://arxiv.org/pdf/2410.00315#page=5) on unattained path joins and [Kam and Ullman, Theorem 4](https://janvitek.org/events/NEU/7580/papers/more-papers/1977-acta-kam-monotone.pdf#page=7) on merging before a transfer | [DSP IV](doc/arithmetic-rewrites.md), [DSP V](doc/additive-rewrites.md) |
| Can one filter realize all the acceptance tests? | [Tether, §§IV–V](https://people.duke.edu/~hpgavin/SystemID/References/Tether-IEEE-TAC-1970.pdf#page=3) on finite numerical data and [Rond, Theorem 3.32](https://journalofsingularities.com/volume17/rond.pdf#page=44) on lifting polynomial relations | [DSP III](doc/stream-equations.md), [DSP V](doc/block-inverse.md) |

## Sampled systems and digital filters

[DSP I](doc/sampled-filter.md) starts a [parallel direction](doc/examples/sampled-systems.md).
The following sources serve different parts of the construction.

- [Steven Herbst, Stanford dissertation, Chapter 3, equations 3.1–3.3](https://www-vlsi.stanford.edu/people/alum/pdf/2106_Herbst_FPGAEmulationOfAnalogCircuits.pdf#page=24)
  gives the RC dynamics and the zero-order hold update. Exact sampling
  here assumes a constant input throughout each interval.
- [Arm, CMSIS-DSP IIR lattice algorithm](https://arm-software.github.io/CMSIS-DSP/main/group__IIR__Lattice.html)
  fixes the sign convention and the delayed backward signal. We specialize
  the real equations to one stage with a negative reflection coefficient.
  No claim about fixed-point or floating-point execution follows.
- [Fagiolini, Greco, Bicchi, Piccoli and Marigo, Symbolic Control for Underactuated Differentially Flat Systems](https://www.centropiaggio.unipi.it/sites/default/files/quantized-ICRA06.pdf)
  study lattice structure of reachable sets under quantized control.
  We fix the observation horizon and distinguish whole records from
  their scalar projections.
- [Akiyama, Frougny and Sakarovitch, Powers of rationals modulo 1 and rational base number systems](https://perso.telecom-paristech.fr/jsaka/PUB/Files/RBNS-abs.html)
  give a neighboring digit expansion problem. Our finite digit words
  enumerate residue classes for a given pole and horizon.
- [Regev and Stephens-Davidowitz, A Reverse Minkowski Theorem, §2.4](https://arxiv.org/pdf/1611.05979#page=12)
  distinguish vertices of the canonical polygon from points on a
  straight segment. The record lattices give examples where all
  minimizing ranks lie on one such segment.

[DSP II](doc/filter-equations.md) investigates which equation rewrites
preserve solutions and the grids of admissible inputs. Its
[comparison with signal-flow and realization theory](doc/filter-equation-neighbors.md)
covers the pinned graph algebra, linear relations, guarded feedback,
behavior, ring realizations, losslessness, lifting and relevant Mathlib
results. The [inverse problem](doc/delay-filtration.md) combines the
ordered filtration criterion of [Grayson](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=14)
with the shift action in [Rossmann, Corollary 4.3](https://torossmann.github.io/files/cyclic.pdf#page=12).
The action on characters distinguishes isometric lattices that need
different numbers of filter outputs.

[DSP III](doc/stream-equations.md) asks which towers of integral tests
come from one finite equation. The [literature comparison](doc/stream-equation-neighbors.md)
relates numerical realization and Hankel rank to finite duality, ring
presentations, postprocessing and exact costs. Its one-gain construction
assumes free copying and addition. Fixed-width formal tap sequences
can still fail rational realization.

[DSP IV](doc/arithmetic-rewrites.md) studies integral rewrite paths.
Its [comparison](doc/arithmetic-rewrite-neighbors.md) relates partial
bijections, restriction categories, Coxeter length, prime-local sorting,
linear realizations and conditional equality to the actual connector
algebra. Local path feasibility does not imply a single global route;
the sum of path domains nevertheless recovers the endpoint domain.

[DSP V](doc/block-inverse.md) recovers ordered multiple-input equations
from all finite acceptance tests. Compare [graphical and behavioral
semantics, Hankel realization and essential poles](doc/block-equations.md),
[finite characters, Fitting ideals and canonical flags](doc/block-characters.md)
and [guarded additive programs](doc/additive-rewrites.md). The residual
calculation gives an effective alternative to a completion argument.
Joining guards can realize more states than a choice among paths.

For cascade order, [Liu and Peled (1975)](https://doi.org/10.1109/TASSP.1975.1162714)
optimize fixed-point roundoff. DSP IV asks whether every intermediate
state stays integral under exact exchanges. The [route comparison](doc/local-to-global.md#when-a-sum-of-routes-succeeds)
separates a path value from the ability to execute a sum of paths.

For finite records, [Kuijper, Pinto and Polderman, Theorem 3.1](https://mathweb.ucsd.edu/~helton/MTNSHISTORY/CONTENTS/2006KYOTO/CONFERENCEWEBSITE/papers/0466.pdf#page=4)
study polynomial kernels on one-sided trajectories over finite rings.
The [bounded FIR test](doc/block-inverse.md#43-how-many-ticks-under-a-finite-impulse-response-promise)
keeps the end of a record observable even when no continuation passes.

The port threshold and endpoint results are derived in the chapter.
These comparisons establish context only. Priority is unassessed.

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

## Tensor products of lattices and their filtrations

**What do we know about the factors?** If we know the slope of each
block, we can compute when each pair enters the tensor product. If we
know only their order, several answers can fit.
For example, the middle two axes in [CCX](doc/tensor-filters.md#switch-the-middle-two-axes)
can enter in either order or together.

| Given | Question | Where to start |
| --- | --- | --- |
| Two Gram matrices | What is the tensor metric? | [XCI](doc/tensor-geometry.md#1-ordinary-euclidean-tensors) |
| Two filtrations with slopes | [Which blocks enter together?](doc/tensor-grades.md) | Chen and Yuan, Corollary 7.3 |
| Two marked diagonal flags without slopes | Which individual stages can occur? | [CCX](doc/tensor-filters.md#every-root-can-be-realized-separately) |
| One proposed order of all tensor axes | Can a single pair of diagonal metrics realize it? | [CCXI](doc/tensor-subgrids.md) and the cancellation papers below |
| Marked sieve readings and their jumps | What changes when factors use the same event? | [CCXIII](doc/sieve-tensors.md) |

### From weighted factors to a tensor filtration

- Huayi Chen and Yijun Yuan, [On the tensor product of semistable Hermitian
  adelic vector bundles over an adelic curve](https://arxiv.org/abs/2611.28474)
  (2026 preprint, numbering from v1). Theorem 1.2 states that maximal
  slopes add for nonzero Hermitian bundles on a proper adelic curve over
  a countable field of characteristic zero. The number field case covers
  Bost's tensor semistability conjecture. [Corollary 7.3](https://arxiv.org/pdf/2611.28474v1#page=48)
  gives the whole weighted Harder–Narasimhan filtration. Pair the grades
  of the factors, add their slopes and take the sums in decreasing order.
  By equation (7.1), all pairs with the same sum contribute to one grade.
  A pair of ranks $r,s$ contributes rank $rs$.
  The authors' [Lean proofs](https://github.com/YijunYuan/AdelicBostConjecture/blob/290aeed66c01138f66a39f50965bfb20d69da8b1/AdelicBostConjecture/Adelic/Induction/Bost.lean#L34-L104)
  are separate from the [local rank proofs](lean/README.md#ccxiv--tensor-grades).
- Jean-Benoît Bost and Huayi Chen, [Concerning the semistability of tensor
  products in Arakelov geometry](https://doi.org/10.1016/j.matpur.2012.09.009)
  (2013). [Problem 1.5](https://arxiv.org/pdf/1203.0216#page=7) asks
  the weighted filtration question. Theorem B proves semistability for
  semistable factors whose ranks multiply to at most nine. That rank
  bound concerns entire lattices. It gives no test by 3×3 restrictions.
- Renaud Coulangeon, [On slopes of isodual lattices](https://doi.org/10.5802/pmb.48)
  (2023), Corollary 2.10 and Theorem 4.6. The paper reduces a minimum
  reduced height calculation to successive quotients under explicit
  hypotheses and proves multiplicativity in certain isodual and anti-isodual cases
  with a signature bound. In Euclidean terms, taking minus the logarithm
  of the minimum reduced height gives the maximal slope.
- Yves André, [On nef and semistable hermitian lattices, and their
  behaviour under tensor product](https://doi.org/10.2748/tmj/1325886284)
  (2011). André uses monoidal categories to study slopes and proves
  tensor semistability for multifiltered vector spaces. In CCX, category
  equations instead test which marked axes a selection must contain.
  Multiplication of graph terms connects ports. The tensor metric comes
  from the Gram matrices.

For an orthogonal axis of squared length $a_i$, the slope is
$-\tfrac12\log a_i$. Pairing it with an axis of squared length $b_j$
gives $-\tfrac12\log(a_i b_j)$. Thus decreasing slopes give exactly the
increasing products used in CCX. With both Gram diagonals $(1,4)$ the
products are $1,4,4,16$. The two middle axes enter together, so the
ranks of the stages are $0,1,3,4$.

[CCXIV](doc/tensor-grades.md) works through a tie between blocks of
ranks six and one. It also checks a nonorthogonal flag and shows why
matching the quotient determinants alone cannot certify semistability.

### Concrete lattices and other tensor constructions

- Chen and Yuan, [Example 3.11](https://arxiv.org/pdf/2611.28474v1#page=18),
  construct a rank-two Specht lattice inside the fourth tensor power of
  the standard rank-two lattice. Its Gram matrix has diagonal entries
  4 and off-diagonal entries 2. This is exactly $2H$ in the notation of
  [IX](doc/parametric-families.md), with squared covolume 12. The two
  vectors span a sublattice of the rank-16 tensor power.
- Vítězslav Kala and Pavlo Yatsyna, [Lifting problem for universal
  quadratic forms](https://doi.org/10.1016/j.aim.2020.107497) (2021),
  [Lemma 4.3](https://arxiv.org/pdf/1808.02262#page=7). For a totally
  real field and a totally positive element of its codifferent, the
  twisted trace of an integer quadratic form is the tensor of the
  twisted trace form and the original form. The trace Gram can have
  off-diagonal entries, so the full Gram rule in XCI matters here.
- Minjia Shi, Wenhao Song and Patrick Solé, [Modular lattices and
  Type IV codes](https://doi.org/10.1016/j.jnt.2026.02.002) (2026).
  The introduction identifies their rank-16 example as the tensor of
  $E_8$ with a rank-two 15-modular lattice. Section 4 describes the
  constructions. The paper studies modularity and theta series, which
  are different data from the order of marked axes.
- Yan Ru Pei, [Maximal slopes of exterior powers and Weyl modules of
  Hermitian lattices](https://doi.org/10.5281/zenodo.24705596), Theorems
  1 and 3, and [Exterior powers of semistable Hermitian lattices of rank
  five](https://doi.org/10.5281/zenodo.24708330), Theorem 1 and Corollary 2
  (2026 preprints). The first uses tensor slope additivity to bound
  maximal slopes of exterior powers. The second reports that the maximal
  slope of the $c$-th exterior power equals the height of the canonical
  polygon at $c$ if every canonical quotient has rank at most five.
  [XCIV](doc/exterior-geometry.md) computes the metric using Gram minors.

### Which orders can one pair of metrics realize?

Taking logarithms turns the ordering of products into the ordering of
row scores plus column scores. This works even with ties. Conversely,
if real scores work, integer scores work too. Each required tie is a
linear equation with integer coefficients and zero right-hand side.
The solution space has a rational basis, so we can approximate the
scores by rational ones within it. A close enough approximation keeps
all strict comparisons. Clear denominators, shift each list to start
at zero and use the integers as exponents of two to get Gram diagonals.

- Federico Castillo and Jean-Philippe Labbé, [Lineup polytopes of
  products of simplices](https://doi.org/10.4171/AIHPD/202) (2025),
  §3.2.1. Proposition 3.11 realizes every constrained two-row tableau,
  including ties.
  Their [table on p. 809](https://ems.press/content/serial-article-files/51425#page=23)
  gives the strict counts below. The chapter totals also allow equal
  products of different pairs, keeping the levels in each factor distinct.

| Realizable orders | 3×3 | 3×4 | 4×4 |
| --- | ---: | ---: | ---: |
| Strict, Castillo and Labbé | 36 | 295 | 6,660 |
| Including ties, [CCX](doc/tensor-filters.md) and [CCXI](doc/tensor-subgrids.md) | 139 | 1,847 | 72,179 |

- Igor Araujo, Alexander E. Black, Amanda Burcroff, Yibo Gao, Robert A.
  Krueger and Alex McDonough, [Realizable Standard Young Tableaux](https://arxiv.org/abs/2302.09194)
  (2023 preprint, revised 2026). [Proposition 2.1](https://arxiv.org/pdf/2302.09194#page=4)
  rules out a strict order when two disjoint sets use each row and
  column equally often and every paired comparison goes strictly
  forward. The [4×4 example](doc/tensor-subgrids.md#four-comparisons-settle-both-examples)
  is one such obstruction. Conjecture 4.1 asks about the converse for
  disjoint sets. CCXI also permits ties. A balanced list of comparisons
  still gives a contradiction if at least one is strict, since multiplying
  them would force the same product to be smaller than itself.
- Dana Scott, [Measurement structures and linear inequalities](https://doi.org/10.1016/0022-2496%2864%2990002-1)
  (1964), applies finite systems of inequalities to measurement.
  [CCXII](doc/tensor-cancellation.md) proves a finite cancellation
  criterion by elimination in Lean. The list may use a comparison
  repeatedly, so this leaves the disjoint-set question separate.
- Peter C. Fishburn, [Cancellation Conditions for Finite Two-Dimensional
  Additive Measurement](https://doi.org/10.1006/jmps.1999.1285) (2001),
  and Che Tat Ng, [On Fishburn's questions about finite two-dimensional
  additive measurement](https://doi.org/10.1016/j.jmp.2016.04.002) (2016)
  and [Part II](https://doi.org/10.1016/j.jmp.2017.10.003) (2018).
  For weak orders the worst-case number of **distinct ordered pairs**
  needed to prove failure is four on 3×4, 4×4 and 3×5, and six on
  4×5. A pair can carry a multiplicity. Even four pairs can involve
  all four rows and all four columns.
- Che Tat Ng, [A basic set of cancellation violating sequences for
  finite two-dimensional non-additive measurement](https://doi.org/10.2478/amsil-2023-0023)
  (2024). Theorems 2.1 and 3.1 combine 105 groups of patterns for the
  full 5×5 grid with patterns embedded from smaller grids. The result
  covers linear orders. The closing remark discusses the extra work
  needed for ties.

[Slinko, §3 and Theorem 1](https://oeis.org/A217090/a217090.pdf#page=6)
credits the general bound on distinct comparisons to Fishburn (1997).
[Li and Ng, p. 397](https://publi.math.unideb.hu/paper/2112/download/10_5486_PMD_2016_7547.pdf#page=9)
also find width six on 3×6. Neither this shape nor 4×5 is a rectangular
restriction of the other.

**Follow-up.** [CCXII](doc/tensor-cancellation.md) constructs a 4×5
example independently. Its six comparisons use every factor level.
All nine single deletions work. The chapter translates cancellation
into category equations and reproduces the 152,933 strict realizations
in Castillo and Labbé's table. It also examines which orders with ties
still need six comparisons.

**Count discrepancy.** [Ullrich and Wilson, Table 1](https://three-mode.leidenuniv.nl/pdf/u/ullrichwilson1993jmp.pdf#page=3)
print 152,934 for the transposed 5×4 case. The [comparison of strict
counts](doc/local-to-global.md#reading-the-published-counts) records
the one-order difference and separates these totals from tied orders.

The tensor survey of 23 December 2026 was extended on 24 December using papers,
preprints and publisher records. It focuses on Euclidean and Hermitian
lattices, tensor semistability, realizable tableaux and cancellation.
We compared statements and examples with local calculations. We did
not independently prove the cited theorems or build the external Lean
project.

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

## Zeta functions from a prime sieve

[Chapter CLXXXVI](doc/sieve-family.md) fixes the prime test and changes
the degrees. The [paper](paper/sieve-family/README.md) uses the graph
and stationary-law references above. Its [claim map](paper/sieve-family/CLAIM_MAP.md)
gives the scope of each formal check.

- Lagarias, Miller and Odlyzko, [Computing π(x)](https://doi.org/10.1090/S0025-5718-1985-0777285-5), for partial sieving functions. The chapter uses a count of surviving cofactors in a single row.
- [NIST DLMF 25.2](https://dlmf.nist.gov/25.2) and Tao's account of [Mertens' theorems](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/) supply the analytic ingredients for the residue and endpoint estimates.
- Marshall, Olkin and Arnold, [Inequalities](https://doi.org/10.1007/978-0-387-68276-1), for convex comparisons under majorization.
- Hall, [On Representatives of Subsets](https://doi.org/10.1112/jlms/s1-10.37.26), supplies the marriage theorem used on blocks between consecutive squares. Artstein, [Distributions of random sets and random selections](https://doi.org/10.1007/BF02762891), provides related selection inequalities. The construction here assigns an eligible prime deterministically to each composite and keeps it for every larger cutoff.

## Tensor products of sieve probability roots

The [dyadic root-tower paper](https://certxiv.org/abs/certxiv:2612.00136v2),
Corollary 1a, characterizes the single jump lattice by its mean over
a full period. [CXCV](doc/root-tower.md) distinguishes those counts
from the window weights used for the metric. [CXCVI](doc/critical-scale.md)
gives the digit jump identities. [CCXIII](doc/sieve-tensors.md)
uses them to compare the full tensor with its restriction to a common
event. It also extends [CXCIX](doc/filter-arrows.md) from repeated
draws at one row to independent draws at different rows and sizes.

## Quantum error correction on sieve supports

[Quantum Error Correction on Least-Prime-Factor Supports](paper/README.md#quantum-error-correction-on-least-prime-factor-supports)
uses the first-divisor classes of the
[ordered sieve, v3, Section 5](https://certxiv.org/abs/certxiv:2612.00128v3)
as allowed sites for two logical states. [CLXXXVIII](doc/quantum-sieve.md),
[CLXXXIX](doc/sieve-periods.md) and [CXC](doc/sieve-radius.md) develop the
full-occupancy examples and bounds. [CXCI](doc/sieve-overlap.md) allows
vacancies and asks how much it costs to distinguish the original errors.
[CCXX](doc/orbit-overlap.md) uses the [v4 paper](https://certxiv.org/abs/certxiv:2612.00131v4)
to explain [two steps in recent RH arguments](#sieve-overlap-and-two-rh-arguments).
The [reproduction guide](paper/quantum-sieve/README.md#reproduction)
links the earlier v3 replay and proofs.

The most direct precedent is
**the same pair of six-component vectors** in Pirandola and coauthors.
The restriction to specified arithmetic supports changes the question.
The comparison below separates the code, the test for correction and
the consequences of fixing the supports.

### Direct precedents for the code

- Emanuel Knill and Raymond Laflamme, [A Theory of Quantum Error-Correcting
  Codes](https://arxiv.org/pdf/quant-ph/9604034#page=13), Theorem 3.2,
  equations (19)–(20). For every error pair the two diagonal overlaps
  must agree and the cross overlaps must vanish. A common nonzero
  diagonal overlap is allowed. The full-occupancy constructions in
  CLXXXVIII–CXC have orthogonal images. CXCI gives a recovery where a
  nonzero phase overlap is compulsory at the minimum.
- Daniel Gottesman, Alexei Kitaev and John Preskill,
  [Encoding a qubit in an oscillator](https://arxiv.org/pdf/quant-ph/0008040#page=3)
  (2001), Section II, equations (8)–(17). Their finite 18-level code
  corrects the same nine errors as the sieve examples. Their general
  family also contains a six-level phase code. Set $n=2,r_1=1,r_2=3$
  in (17). The logical states occupy the even and odd sites respectively.
  Their normalized sum and difference are the uniform and alternating
  vectors. This specialization protects against phase shifts alone.
- Stefano Pirandola, Stefano Mancini, Samuel L. Braunstein and David
  Vitali, [Minimal qudit code for a qubit in the phase-damping channel](https://arxiv.org/pdf/0705.1099#page=2),
  *Physical Review A* **77**, 032309 (2008), Section II.B, equations
  (13)–(15). They explicitly give the uniform and alternating vectors
  for a six-level system. Section II.C, equations (16), (23)–(24),
  gives $4k+2$ levels for their construction with $k$ shifts of one
  kind. In CLXXXVIII these vectors occur on the block register, each
  paired with a different residue state. The proof that five blocks
  fail allows arbitrary amplitudes on the two prescribed supports.

### Overlap cancellation and quantum code design

- Linshu Li et al., [Phase-engineered bosonic quantum codes](https://doi.org/10.1103/PhysRevA.103.062427),
  *Physical Review A* **103**, 062427 (2021). The [preprint](https://arxiv.org/pdf/1901.05358#page=2)
  was titled *Designing good bosonic quantum codes via creating destructive
  interference*. Relative phases can suppress overlaps between corrupted
  logical states. They study bosonic errors including excitation loss.
  The sieve examples require exact cancellations for a finite set of
  cyclic shifts and phases.
- Ramis Movassagh and Yingkai Ouyang, [Constructing quantum codes from
  any classical code and their embedding in ground space of local
  Hamiltonians](https://arxiv.org/pdf/2012.01453#page=7),
  *Quantum* **8**, 1541 (2024), Lemmas 1 and 2 in the linked edition.
  Classical distance takes care of bit shifts in their setting. A
  linear kernel matches diagonal phase data on disjoint supports.
  In the full-occupancy examples shifted supports intersect, so a
  second kernel constrains products from different logical states.
- Yingkai Ouyang, [Permutation-invariant qudit codes from
  polynomials](https://arxiv.org/abs/1604.07925), *Linear Algebra and
  its Applications* **532**, 43–59 (2017). Multiple polynomial roots
  at roots of unity enforce conditions for permutation-invariant
  codes on several systems. In CLXXXIX two cubics on one cyclic
  register separately cancel cross products and squared magnitudes.

### When overlap is necessary

- [Gottesman, pp. 2–3](https://arxiv.org/pdf/quant-ph/9604038#page=2)
  distinguishes linearly independent error images from orthogonal ones.
  [Choi, Kribs and Życzkowski, p. 4, Theorem 3(ii)(a)](https://arxiv.org/pdf/quant-ph/0511101#page=4)
  give a precedent for forced overlap. For four distinct eigenvalues
  of a unitary, the intersection of the spectral diagonals determines
  its rank-two scalar compression. A nonzero intersection forces
  overlap for the identity and that unitary.
- [Du et al.](https://doi.org/10.1038/s41534-025-01155-1) study a norm
  of off-diagonal Knill–Laflamme coefficients. The sieve paper fixes
  the original Weyl operators and measures the largest phase moment.
  For optional occupancy on classes 3 and 5, position radii 7–9 and
  phase radius $B\ge1$, requiring orthogonal images costs exactly $B$
  additional periods. [Section 13](https://certxiv.org/abs/certxiv:2612.00131v4)
  separates this cost from the established recovery criterion.
- [Knill, Laflamme and Viola, proof of Theorem 4](https://arxiv.org/pdf/quant-ph/9908066#page=3)
  use convex weights to match diagonal data. [Olarte and Santos,
  Section 2.3](https://arxiv.org/pdf/1906.05764#page=5) explain the
  alternating signs of circuits on a trigonometric moment curve.
  The sieve argument first forces separation on short registers and
  then builds the weights on alternating sites in prescribed classes.
  [Peherstorfer, Theorem 3.1](https://arxiv.org/abs/1001.2451) gives
  context for the positive quadrature argument in Section 11.
  The [source guide](https://github.com/kummahiih/quantum-sieve-verification/blob/1baefa89b7eceb79ac48fecfc4ed6476cc73d911/SOURCES.md)
  identifies the editions and the role of each result.

### Occupied supports and their lattices

[CCIX](doc/quantum-supports.md) continues the optional-occupancy
question. The [v3 quantum paper, Theorems 5–7 and Section 14](https://certxiv.org/abs/certxiv:2612.00131v3)
selects an alternating witness for existence and proves minimum
lengths. It allows solutions with extra sites. Its count of 4,725
at position radius 7 and phase radius 1 is after three necessary
tests. CCIX keeps the whole support, uses additional self-lag tests
and then constructs amplitudes positive on every selected site.
This gives 425 feasible supports and a formula for all positive
phase radii in the middle range.

- The [Knill–Laflamme comparisons](https://arxiv.org/pdf/quant-ph/9604034#page=13)
  and the [separation and kernel construction of Movassagh and
  Ouyang](https://arxiv.org/pdf/2012.01453#page=7) explain how
  displacement and phase tests can be treated separately. Here
  separation **within** each word must first be proved, because
  cancellation at a short lag could otherwise preserve a code.
- J. A. Olarte and F. Santos, [Hypersimplicial subdivisions](https://arxiv.org/pdf/1906.05764#page=5),
  Section 2.3. Minimal dependencies of the trigonometric cyclic
  configuration have alternating signs. S. Müller and G. Regensburger,
  [Elementary vectors and conformal sums in polyhedral geometry](https://arxiv.org/pdf/1512.00267#page=6),
  Theorem 3, give the general decomposition into sign-compatible
  elementary vectors. CCIX uses the special fact that all runs have
  at most two sites, so two alternating laws already suffice to
  realize the full support.
- S. Abramsky, R. S. Barbosa, K. Kishida, R. Lal and S. Mansfield,
  [Possibilities determine the combinatorial structure of probability
  polytopes](https://arxiv.org/pdf/1603.07735#page=8), Theorem 5.4.
  In standard form, point supports determine the face lattice.
  The independent choices of one or both members of each double
  run give the cubes in CCIX. The phase block determines a point of
  a specified cube by a separate Vandermonde argument.
- [Bandelt and Chepoi, Propositions 2.4–2.5](https://www.math.ucdavis.edu/~saito/data/LapEig/bandelt-chepoi-metric-graphs-survey.pdf#page=7)
  relate majority closure to median graphs and binary constraints.
  [The earlier comparison](#majority-closure-and-exact-checking)
  covers these facts for checksums. The new questions are the least
  number of ordinary root sets covering a fixed logical support
  family and the dimension required by an affine map from one
  Boolean root set. Prefix bits for ordered alternatives are
  standard [order encoding](https://doi.org/10.1007/s10601-008-9061-0).

Three objects should be distinguished. The integer lattice uses
differences of site indicators. The face lattice orders faces of a
probability polytope. The complex error Gram matrix records inner
products of corrupted states. CCIX derives the first lattice and its
canonical filtration, then relates the second to the third on a
specified set of sites. The [three-support counterexample](doc/quantum-supports.md#a-fixed-error-gram-can-still-force-a-false-root)
uses trigonometric interpolation on five nodes and rational sign
bounds. It shows why knowing the whole error Gram and one logical
word still leaves an obstruction on raw site bits. The two
independent site changes generate a lattice of Gram determinant 20.

This follow-up on 23 December 2026 looked at the published claim
map and proofs, trigonometric circuits, nonnegative linear systems,
quantum code constructions and binary root descriptions. These
sources provide the general machinery. The search did not locate
the combined support classification, filtration and equation counts
for these prescribed classes. This gives no priority guarantee.

### The same calculations in Fourier analysis

- D. Chu, [Polyphase codes with good periodic correlation properties](https://doi.org/10.1109/TIT.1972.1054840),
  *IEEE Transactions on Information Theory* **18**, 531–532 (1972).
  [CXC](doc/sieve-radius.md) uses a length-five quadratic phase to
  eliminate cyclic self overlaps. The chapter derives its correlation
  directly and separately proves the limits on the position radius.

- Zhifan Ye et al., [Low Ambiguity Zone](https://arxiv.org/pdf/2202.04793#page=3)
  (2022), Section II, equations (3) and (6). Their periodic
  cross-ambiguity function is exactly the overlap of a sequence with
  a shifted and modulated sequence, with the source as the first
  argument. Vanishing on the rectangle of error differences, except
  for each self overlap at the origin, is the orthogonal-image test
  used here. Bounds assuming constant magnitude at **every** site
  need separate justification for sparse sequences.
- Xiuping Peng et al., [Zak-Transform-Induced Optimal Sequences and
  Their Applications in OTFS](https://arxiv.org/pdf/2502.05853#page=3),
  Definition 6, equation (3). Holding the residue fixed and taking a
  Fourier transform along the blocks is the finite Zak transform up
  to normalization. In quantum recovery the frequency is used
  coherently, since reading it out can disclose the logical value.
- James L. Massey, [The Discrete Fourier Transform in Coding and
  Cryptography](https://www.isiweb.ee.ethz.ch/papers/arch/mass-1998-2.pdf)
  (1998), Section II, Theorem 1 and the paragraph following it.
  The consecutive-zero argument behind the BCH bound explains the
  support count in CLXXXVIII. Five consecutive zeros require at least
  six nonzero terms. The chapter gives a direct complex Vandermonde
  proof. This count by itself does not construct a code.

### Arithmetic of the new examples

- László Tóth, [Sums of products of Ramanujan sums](https://arxiv.org/pdf/1104.1906#page=1)
  (2012), equations (1)–(2). The sum over primitive roots at frequency
  one is the Möbius function. It obstructs constant magnitudes in one
  or two periods. The divisor formula also evaluates the exact
  integer trace used by the verifier.
- Keith Conrad, [Linear independence of characters](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf#page=2),
  Section 3, page 2, footnote 1 to Example 3.2. Primitive roots of squarefree order form a
  rational basis. CLXXXIX uses this to determine the integer lattice
  of crossing products. The argument does not assume independence
  over the complex numbers.
- C. Lei and A. Vourdas, [Fast Fourier transforms and fast Wigner and
  Weyl functions in large quantum systems](https://arxiv.org/pdf/2405.05163#page=4),
  Section II.B, equations (9)–(12), give the coprime coordinate
  arithmetic. CLXXXIX derives the character factorization directly,
  including the factor 2, and uses the independent coordinates at 5
  and 7 to choose amplitudes.
- José I. Latorre and Germán Sierra, [Quantum Computation of Prime
  Number Functions](https://arxiv.org/pdf/1302.6245#page=1) (2014),
  Section II, form a superposition of primes to study their distribution.
  The supports here include composite numbers classified by their
  **least** prime divisor. A prime-state preparation result does not
  provide an error-correction theorem.

### Scope of the comparison

This targeted survey on 19 December 2026 covered arXiv full text,
journal records and author-hosted papers. Search terms included
single-qudit shift and phase codes, sign-altered codewords, prescribed
supports, least prime factors, zero ambiguity zones, finite Zak
transforms and cyclotomic bases. The cited works already supply the
six-level phase mechanism and the general correction criterion.
We found no statement in these sources of the minimum period counts
for the exact pair of first-divisor supports in CLXXXIX. This is a
limit of the search and gives no priority guarantee.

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
   [CIX](doc/minima-filtration-examples.md) compares the short-span and canonical flags on planes.
3. [A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates](https://github.com/anthropics/formal-math/blob/main/lattices/papers/03-converse-of-the-dual-attack.pdf).
   [Pinned statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P03.lean).
   [CIX](doc/minima-filtration-examples.md) uses the same minima definition as Paper 2. Count the example once.
4. [Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE in dimension kn with exponential modulus](https://github.com/anthropics/formal-math/blob/main/lattices/papers/04-pke-from-gapsvp-classical.pdf).
   [Pinned statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P04.lean).
   Compare [normalized covolume](doc/normalized-covolume-translation.md) and [duality](doc/dual-lattice-examples.md). The precise normalization still needs comparison.

The pinned overview explicitly describes the results as asymptotic and
not practical for ML-KEM/ML-DSA parameter sets. Its
[departures ledger](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/docs/departures.md)
records differences between printed and formal statements. This library
does not reproduce the reduction algorithms or claim cryptographic
consequences. The [historical checklist](doc/four-paper-geometry-salvage-2026-12-05.md)
tracks classical mathematical reuse, with source locators, scope and
verification gates. The [current coverage map](doc/lean-lattice-coverage.md#earlier-sources) records later work.

## Arithmetic persistence

[CCXXIX](doc/arithmetic-persistence.md) follows **marked rational
spans** as the integral structure changes. The [OpenAI Math entry](doc/openai-math-neighbors.md#389-which-stages-survive-every-chain)
locates the finite flag observation. The [paper comparison](doc/arithmetic-persistence.md#12-sources-proof-scope-and-paper-potential)
links the three relevant certXiv editions and verification commits.

### Comparison and modification

- Daniel Grayson, [Reduction theory using semistability](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=14),
  Corollaries 1.29–1.31. Restriction, quotient and splicing are classical.
  The new computation uses certified arithmetic cuts to choose the
  sections before invoking a solver. See also [the modular lattice results](#canonical-polygons-and-restriction).
- Huayi Chen, [Convergence des polygones de Harder–Narasimhan](https://www.numdam.org/item/10.24033/msmf.432.pdf#page=44),
  Proposition 2.2.4 and Corollary 2.2.6. A linear map shifts the
  filtration by its height. Negate degree slopes and change the log
  base. For the identity on the common rational space and a fixed
  real metric the forward and reverse allowances are $\log_2 t_d$
  and $-\log_2 t_1$. [Theorem 4.2](doc/arithmetic-persistence.md#displacements-matched-by-flag-position)
  gives a layer proof and tracks sums for the relative positions.
- Sébastien Boucksom and Dennis Eriksson, [Spaces of norms, determinant
  of cohomology and Fekete points in non-Archimedean geometry](https://doi.org/10.1016/j.aim.2020.107501),
  §§2.5–3.1. Compare their relative spectra, distances and majorization.
  Our exterior powers carry the filtration induced by the two flags.
  No compatibility of canonical lattice discovery with exterior powers
  is assumed.
- Yassine El Maazouz, Gabriele Nebe and Leonie Stanojkovski,
  [Bolytrope orders](https://arxiv.org/pdf/2111.11244#page=4),
  Definition 3.1, Remark 3.3 and Lemma 3.4. The local exponent spread
  is the graph distance on vertices in the affine building. The global
  weighted sum in CCXXIX also differs from the earlier [intersection
  index height](doc/relative-lattice-height.md), which can change
  under scaling just one lattice.
- Serin Hong, [On nonemptiness of Newton strata](https://arxiv.org/pdf/2209.08374#page=19),
  Proposition 3.3.4 and Theorem 3.3.5. For minuscule modifications
  and distinct slopes more than one apart, the breakpoint abscissae
  enter a nonemptiness criterion on the Fargues–Fontaine curve.
  This is a close analogue in another category. Alex Eskin and Hee Oh,
  [Ergodic theoretic proof of equidistribution of Hecke points](https://arxiv.org/pdf/math/0409507#page=2),
  Theorem 1.2, consider growing-degree averages. Our law is finite
  and constrains all intermediate times.
- Michael Lesnick, [The Theory of the Interleaving Distance on
  Multidimensional Persistence Modules](https://arxiv.org/pdf/1106.5305#page=9),
  §2.2. Centering the two price shifts gives an interleaving by
  inclusions of size half the spread. Arbitrary isomorphisms of
  filtered vector spaces can forget the specified embedding.

### Flag counts and shape estimates

- Andrew Berget and Jia Huang, [Cyclic sieving of finite Grassmannians
  and flag varieties](https://arxiv.org/pdf/1106.1928#page=14),
  §4.4. Compare the echelon cells over parabolic data and freedom
  outside the diagonal blocks. Alexander Gnedin and Grigori Olshanski,
  [q-exchangeability via quasi-invariance](https://arxiv.org/pdf/0907.3275),
  §§3, 5 and 9, treat weighted shuffles and invariant flags.
  Reversing the inversion convention for deletion gives weights
  proportional to $(1/p)^{\mathrm{inv}(w)}$.
- I. G. Macdonald, [Symmetric Functions and Hall Polynomials](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=194),
  second edition, Chapter II, §2. Hall products count module filtrations
  with fixed quotient types. The [subgroup recurrence](doc/arithmetic-persistence.md#general-finite-quotients)
  adds the test at each embedded state.
- Uri Shapira and Barak Weiss, [A volume estimate for the set of stable
  lattices](https://www.numdam.org/item/10.1016/j.crma.2014.08.019.pdf#page=2),
  Proposition 3. Their stable means semistable in this chapter.
  The simultaneous Rankin bounds imply [Corollary 7.2](doc/arithmetic-persistence.md#7-when-no-block-can-split).
  In [Stable lattices and the diagonal group](https://arxiv.org/pdf/1609.08481#page=8),
  Lemma 2.8 controls sums of nearly minimal subgroups. Compare
  [Lemma 8.2](doc/arithmetic-persistence.md#an-integral-basis-for-nearly-minimal-sections),
  which uses the angle defect to obtain a distributive family and
  an integral basis for simultaneous primal and dual comparisons.

## Extremal geometry of arithmetic persistence

[CCXXX](doc/extremal-persistence.md) compares probabilities over
semistable Euclidean shapes. The preceding [arithmetic references](#arithmetic-persistence)
give the filtration and finite-flag background. Grayson's splicing
and Chen's filtered map comparison explain how to order endpoints.
The new question is how often the order fails on one random path.

### Cheap sections and common bases

- Shapira and Weiss, [Stable lattices and the diagonal group](https://doi.org/10.4171/JEMS/628),
  [Lemma 2.8 and (2.11)](https://arxiv.org/pdf/1609.08481#page=8).
  Their sum bound for near minimizers allows dimension-dependent
  deterioration. Restricting to inclusion-minimal witnesses in
  [§6](doc/extremal-persistence.md#6-a-uniform-comparison-by-changing-the-random-flag)
  keeps the same slope bound on sums by supermodularity. Their
  [volume estimate, Proposition 3](https://www.numdam.org/item/10.1016/j.crma.2014.08.019.pdf#page=2)
  concerns the opposite regime of simultaneous **large** proper
  section volumes on most high-dimensional lattices.
- Oded Regev and Noah Stephens-Davidowitz,
  [A reverse Minkowski theorem](https://annals.math.princeton.edu/2024/199-1/p01),
  Annals of Mathematics 199 (2024). Compare the stability hypothesis
  and Gaussian mass estimates. Our elementary count in §8 separates
  primitive subspaces by rank and congruence, allowing loose bounds
  on the prime.
- A. A. Klyachko, [Equivariant bundles on toral varieties](https://doi.org/10.1070/IM1990v035n02ABEH000707),
  Math. USSR-Izvestiya 35 (1990), [Remark 2.2.2 and equation (6.2)](https://pzhou.org/_media/blog/alexander_a_klyachko.pdf#page=30).
  The sum-intersection criterion there is attributed to Johnson.
  Theorem 6.1.2 gives the vector space Helly theorem. See also Amir
  Jafari and Kiumars Kaveh, [Helly theorems for lattice of flats of
  a matroid](https://arxiv.org/abs/2610.36566), Theorem 1.1 and
  Proposition 4.4. One can test common adaptation on subfamilies
  of size at most rank plus one. The uniform circuit shows sharpness.
  In general matroids distributivity alone can miss the rank condition.
  [Section 5](doc/extremal-persistence.md#5-how-much-simultaneous-adaptation-survives)
  uses arithmetic cost to force compatibility of small arrangements
  and checks saturation separately.
- Rudrendra Kashyap, Kiumars Kaveh, Christopher Manon and
  Boris Tsvelikhovskiy, [A Helly theorem for the Bruhat–Tits building](https://arxiv.org/abs/2611.17844).
  Their common apartment problem uses full lattices over a discrete
  valuation ring. Here integral adaptation concerns sections of
  different ranks in a single Euclidean lattice.

### Shape and incidence

- Matthew Fickus, John Jasper, Emily J. King and Dustin G. Mixon,
  [Equiangular tight frames that contain regular simplices](https://arxiv.org/pdf/1711.07081#page=6),
  Theorem 3.1. Compare dependent sets at the Welch bound in an
  equiangular tight frame. In §3 tightness follows from equality in
  trace and the integer indices of all deletions. The circuit constant
  is an elementary Cauchy–Binet deduction.
- Avner Ash and Mark McConnell, [Cohomology at infinity and the
  well-rounded retract for general linear groups](https://doi.org/10.1215/S0012-7094-97-09015-3),
  [§4](https://arxiv.org/pdf/math/9611220#page=11), on successive
  minima and the retraction. Christine Bachoc, Renaud Coulangeon
  and Gabriele Nebe, [Designs in Grassmannian Spaces and Lattices](https://doi.org/10.1023/A:1020826329555),
  [§§5–6](https://www.math.u-bordeaux.fr/~cbachocb/articles/grassmann.pdf#page=12),
  connect projection perfection, eutaxy and local maxima of the
  Rankin function. Their 4-design criterion fixes the section rank.
  The first large-prime competitor here uses two different ranks.
- Ameera Chowdhury and Balázs Patkós,
  [Shadows and intersections in vector spaces](https://doi.org/10.1016/j.jcta.2009.10.010),
  and Benjamin Rossman, [Thresholds in the Lattice of Subspaces](https://arxiv.org/abs/1910.00656),
  Theorem 1. Shadow bounds control densities across adjacent levels
  of the subspace lattice. Avoiding a fixed family of contained
  witnesses gives such a downward-closed set. Our comparison uses
  both the primal and annihilator processes of one flag. The
  [flag cell and shuffle references](#flag-counts-and-shape-estimates)
  explain the sampling weights.

**Search scope, 1 January 2027.** The check covered the above primary
texts, arXiv and web-indexed articles on stable lattices, small
sublattice determinants, simultaneous splitting, common apartments,
simplex circuits, Rankin extrema and finite-field shadows. The
common-basis criteria strengthen the tools available for Lemma 8.2.
We found no result in these sources giving the four-space arithmetic
threshold, the joint flag comparison or the first hyperplane transition.
This is a targeted search, not evidence of priority.

## Recovering a filtration from observations

[Overarching question and proofs](doc/structural-recovery.md)
· [Four papers and verification records](doc/research-directions.md#papers-and-verification)
· [Group-valued readings](#choosing-observations)
· [Rikula’s thesis and excess entropy](#excess-entropy-and-observation-lattices)

The existence of a canonical chain is classical. Our question is what
a specified collection of readings determines about that chain.
The distinction matters even with exact data.

### Canonical polygons and restriction

- Hugues Randriambololona, [Harder–Narasimhan theory for linear codes](https://doi.org/10.1016/j.jpaa.2018.10.006)
  (2019), [preprint, Lemma 5, Theorem 6 and Lemma 10](https://arxiv.org/pdf/1609.00738#page=8).
  The general result applies to finite-length modular lattices with
  their height rank. Every polygon vertex has a unique representative,
  the representatives form a chain, and a competitor of the same
  rank loses at least the adjacent slope gap. Negate the cost to use
  his upper degree polygon. Lemma 10 also treats order reversal.
- Christophe Cornut, [On Harder–Narasimhan filtrations and their
  compatibility with tensor products](https://doi.org/10.5802/cml.49)
  (2018), [§§2.1 and 2.4, Proposition 2.12](https://www.numdam.org/item/10.5802/cml.49.pdf#page=17).
  A strictly increasing real modular rank is allowed. Semistability
  of the graded intervals and a variational inequality characterize
  the filtration. The metric projection onto a sublattice in §2.4.4
  assumes a degree induced by a filtration. Arbitrary probes may
  even fail to form a sublattice.
- Oded Regev and Noah Stephens-Davidowitz, [A Reverse Minkowski
  Theorem](https://arxiv.org/pdf/1611.05979#page=12), §2, Lemma 2.4,
  credit Stuhler for the determinant inequality. Their proof removes
  the intersection and projects orthogonally. Passing from a sum to
  its saturation introduces the index in the
  [defect formula](doc/structural-recovery.md#euclidean-lattice-sections).
  See also [Grayson](#lattice-filtration-and-the-pinned-source).
- The repository already covers the [strict local criterion](doc/slope-polygon-criterion-translation.md)
  and [recovery from a finite candidate polygon](doc/slope-candidate-polygon-translation.md),
  including the strict factor of two in the slope-gap test. The
  [restriction argument](doc/structural-recovery.md#2-restriction-and-stability)
  uses supporting lines and submodularity on the full domain. It also
  accounts for errors in the observed costs.

### Prices, entropy and ties

- Donald M. Topkis, [Minimizing a Submodular Function on a Lattice](https://doi.org/10.1287/opre.26.2.305)
  (1978), gives general conditions for monotone optimal choices as a
  parameter varies. Paul Milgrom and Chris Shannon, [Monotone
  Comparative Statics](https://web.stanford.edu/~milgrom/publishedarticles/Monotone%20Comparative%20Statics.pdf#page=8)
  (1994), Corollary 2 and Theorem 4′, give the sublattice of ties
  and monotonicity of every selection under strict single crossing.
  Here the strict increase of rank supplies that crossing condition
  when maximizing price times rank minus cost.
- Satoru Fujishige, [Polymatroidal dependence structure of a set of
  random variables](https://doi.org/10.1016/S0019-9958(78)91063-X)
  (1978), relates entropy polymatroids to principal partitions.
  See also [Theory of Principal Partitions Revisited](https://doi.org/10.1007/978-3-540-76796-1_7)
  (2009), [author’s version](https://www.kurims.kyoto-u.ac.jp/~fujishig/Preprint010208.pdf),
  Lemma 1, Theorem 2 and §4.1, Theorem 31. Tied minimizers of a
  submodular set function form a distributive lattice. The strict
  parameter comparison orders the choices across prices. Here the
  domains are subsets of positions, and arbitrary unions of windows
  need not be windows.
- Chung Chan, Ali Al-Bashabsheh, Qiaoqiao Zhou and Tie Liu,
  [Duality between Feature Selection and Data Clustering](https://arxiv.org/pdf/1609.08312#page=4)
  (2016), equations (4.1)–(4.3), Proposition 4.1, Appendix B and
  Theorem 5.1. Their feature-selection objective applies directly
  to a uniform hidden coset. The target is the coset and the features
  are the independent coordinates of one unconditional reading.
  A price optimizer solves its fixed-size problem. The converse
  can fail. Theorem 5.1 relates the optimizer to a block in an
  optimal partition on the features together with the target.
- Victor K. Wei, [Generalized Hamming weights for linear codes](https://doi.org/10.1109/18.133259)
  (1991), and [Randriambololona, equation (48) and Lemma 31](https://arxiv.org/pdf/1609.00738#page=23).
  For a prime alphabet, the successive information thresholds in
  the [coset model](doc/structural-recovery.md#5-when-predictive-information-measures-a-lattice-section)
  are generalized weights of the dual code. The vertices of the
  concave envelope of the best information at each view size
  select a nested subsequence of minimum supports. Simultaneous
  minimum supports at every dimension require an additional chain
  condition.

### Partial data and entropy realizations

- Petr Hliněný, [The Tutte polynomial for matroids of bounded branch-width](https://www.fi.muni.cz/~hlineny/plain/papers/bwtutte-cpc.pdf)
  (2006), §§3–4 of the author's manuscript. Intersections with a shared
  boundary determine the rank lost on combining two spans.
  [Chapter CCXXVII](doc/forced-stages.md) illustrates how the
  [forced stages paper](https://certxiv.org/abs/certxiv:2612.00231v1) uses mixed observations
  to test which pairs of subgroup arrangements can occur together.
- M. Baker, O. Lorscheid, Z. Walsh and T. Zhang,
  [The foundation of generalized parallel connections, 2-sums, and
  segment-cosegment exchanges of matroids](https://arxiv.org/abs/2404.10656),
  Theorems A and C. Compare the gluing hypotheses with the
  [question about projective classes](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=22).
  Our two sides need not share a labeled flat. The
  [matroid follow-up](https://certxiv.org/abs/certxiv:2612.00232v1) answers the question for
  complementary minors over prime fields. [Section 16](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=23)
  compares its criterion with generalized parallel connections and 2-sums.
- Pauli Rikula, [Finite price certificates for canonical lattice stages](https://certxiv.org/abs/certxiv:2612.00235v1).
  [Theorem 8.4](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=18) uses Gallai’s interval theorem to
  count the prices needed for a forced stage. [Section 9.1](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=22)
  separates this number from the number of rectangles needed to cover
  the compatibility relation.

- Umang Bhaskar and Gunjan Kumar, [Partial Function Extension with
  Applications to Learning and Property Testing](https://arxiv.org/pdf/1812.05821#page=9)
  (2018 preprint), Theorem 7(2). For subsets they reduce existence
  of a submodular extension to a family inside the lattice closure
  of the observations. Our [identifiability question](doc/structural-recovery.md#3-what-the-readings-alone-determine)
  asks which stages all compatible extensions share.
- Deeparnab Chakrabarty and Zhiyi Huang, [Testing Coverage Functions](https://arxiv.org/pdf/1205.1587#page=3)
  (2012), equations (1)–(2) and Theorem 1.1, give the invertible
  transform between set values and coverage weights and characterize
  coverage by nonnegative weights. It explains how the missing-domain
  construction changes a single scalar reading.
- Mahmoud Abo Khamis, Phokion G. Kolaitis, Hung Q. Ngo and Dan Suciu,
  [Bag Query Containment and Information Theory](https://homes.cs.washington.edu/~suciu/bag-containment-pods-2020.pdf#page=16)
  (2020), §3.3 and Corollary B.3. Nonnegative combinations of their
  step functions are entropic. A shared random variable contributes
  its entropy exactly when the observed set meets its support.
  This realizes the two cost functions as joint entropy profiles.
  Agreement of scalar entropies is weaker than agreement of laws.

## Neural network compression

[Canonical lattice filtrations and neural network compression](doc/neural-compression.md)
asks what the covolume filtration of a layer's input lattice tells us
about the output error after compression. Pauli Rikula,
[Can a lattice filtration improve channel pruning?](https://certxiv.org/abs/certxiv:2701.00007v1) (certXiv, 2027),
[Proposition 4 and Theorem 5](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf#page=6), separates what
the polygon can determine from what the two refitted loss curves
can certify. See the [Lean declarations checked for v1](https://certxiv.org/api/v1/papers/certxiv:2701.00007/editions/1/evidence).

### Pruning and matrix comparisons

- El Halabi, Srinivas and Lacoste-Julien, [Data-Efficient Structured
  Pruning via Submodular Optimization](https://papers.neurips.cc/paper_files/paper/2022/file/ed5854c456e136afa3faa5e41b1f3509-Paper-Conference.pdf#page=3)
  (NeurIPS 2022), equations (1)–(4) and Proposition 3.1. Samples are
  rows. They jointly refit on retained columns and use weak
  submodularity to approximate the explained part of the squared norm.
- Kurtić, Frantar and Alistarh, [ZipLM: Inference-Aware Structured
  Pruning of Language Models](https://proceedings.neurips.cc/paper_files/paper/2023/file/ced46a50befedcb884ccf0cbe8c3ad23-Paper-Conference.pdf#page=3)
  (NeurIPS 2023), equations (1)–(4) and Algorithm 1. Samples are columns.
  The inverse of a principal block of the inverse Hessian scores
  simultaneous removals. The chapter uses an undamped population
  second moment and charges one unit per retained channel.
- Das and Kempe, [Approximate Submodularity and its Applications:
  Subset Selection, Sparse Approximation and Dictionary Selection](https://jmlr.org/papers/volume19/16-534/16-534.pdf#page=17)
  (JMLR 2018), Lemma 17 and Theorem 21. Their spectral estimate for
  summed individual projections applies to the normalized dual
  regressors. Their oblivious selection maximizes explained energy.
  We minimize lost energy on the dual side.
- Mariet and Sra, [Diversity Networks: Neural Network Compression
  Using Determinantal Point Processes](https://arxiv.org/pdf/1511.05077v6)
  (ICLR 2016), §§2.1–2.2. They sample a diverse retained set and
  reweight it by projection. Determinant weighting there defines a
  probability law on subsets.
- Hu, Grubb, Bagnell and Hebert, [Efficient Feature Group Sequencing
  for Anytime Linear Prediction](https://www.auai.org/uai2016/proceedings/papers/86.pdf)
  (UAI 2016), equation (1) and Section 3. Reversing deletion gives
  retained prefixes. Their objective specializes to regression against
  the layer output. A factor on explained variance leaves an additive
  term in residual loss. The two-pass theorem compares residuals to
  one designated path at the same budgets.
- Stanley, [The Descent Set and Connectivity Set of a Permutation](https://cs.uwaterloo.ca/journals/JIS/VOL8/Stanley/stanley80.pdf)
  (2005), equation (1). Express the flag in score positions. Its
  connectivity set is exactly the set of interior common cuts.
  Adjacent-rank inclusions also permit switches away from a cut.
- Nagano and Kawahara, [Structured Convex Optimization under Submodular
  Constraints](https://auai.org/uai2013/prints/papers/151.pdf#page=7)
  (UAI 2013), Section 5. Their decomposition algorithm takes at most
  twice the ground-set size minus one maximal-minimizer calls.
  A modular shift makes the section cost increasing and translates
  the price. One such call can involve many determinant evaluations.
- Allen-Zhu, Li, Singh and Wang, [Near-Optimal Design of Experiments
  via Regret Minimization](https://proceedings.mlr.press/v70/allen-zhu17e.html)
  (ICML 2017), §2. A- and D-optimality compare inverse trace and
  determinant criteria for sums of design matrices of fixed shape.
  Deleting channels changes the size of the precision block.
- Eckart and Young, [The Approximation of One Matrix by Another of
  Lower Rank](https://doi.org/10.1007/BF02288367) (1936). Their
  least-squares approximation gives a relaxation after absorbing the
  square root of the input metric into the target.
- Engel and Schneider, [Matrices Diagonally Similar to a Symmetric
  Matrix](https://people.math.wisc.edu/hans/paper_archive/scanned_papers/hs062.pdf)
  (Theorem 3.5). For real symmetric matrices, principal minors on
  singletons, pairs and chordless cycles determine the matrix up to
  diagonal sign conjugation. This underlies the chapter's test for
  identifying the output loss.

### Entropy and precision allocation

- [Fujishige's principal partitions](#prices-entropy-and-ties),
  [Theorems 16–18](https://www.kurims.kyoto-u.ac.jp/~fujishig/Preprint010208.pdf#page=14).
  The breakpoints give a lexicographically optimal base. Adding a large
  modular term makes a finite log determinant cost monotone and shifts
  every breakpoint by the same amount.
- Arie Tamir, [Least Majorized Elements and Generalized Polymatroids](https://www.math.tau.ac.il/~atamir/least_95.pdf)
  (1995), Corollary 3.3 and §4. The fixed-sum case relates least
  majorization to the lexicographically optimal base. CCXXVIII
  proves the partial-sum comparison directly and tracks the full
  lattice under changes of grid spacing.
- Krause, Singh and Guestrin, [Near-Optimal Sensor Placements in
  Gaussian Processes](https://jmlr.org/papers/v9/krause08a.html)
  (JMLR 2008), §§2–3. Gaussian conditional variances determine entropy
  increments. Their sensor objective uses mutual information between
  observed and unobserved sites.

### Quantization and training

- Tseng, Chee, Sun, Kuleshov and De Sa, [QuIP#: Even Better LLM
  Quantization with Hadamard Incoherence and Lattice Codebooks](https://proceedings.mlr.press/v235/tseng24a.html)
  (ICML 2024), §§4.1–4.2. After randomized Hadamard preprocessing,
  block rounding uses E8P, a finite codebook built from the E8 lattice.
- Savkin, Porat, Ordentlich and Polyanskiy, [NestQuant: Nested Lattice
  Quantization for Matrix Products and LLMs](https://proceedings.mlr.press/v267/savkin25a.html)
  (ICML 2025), §3. Scaling a lattice by a positive integer gives a
  sublattice of the same rank. The finite quotient labels codewords.
  The canonical stages in our chapter increase in rank.
- Zhang, Wu, Wang and Lin, [Learning Grouped Lattice Vector Quantizers
  for Low-Bit LLM Compression](https://proceedings.neurips.cc/paper_files/paper/2025/hash/a0183ad2088503d707669e1d222bc8c4-Abstract-Conference.html)
  (NeurIPS 2025), §3, equations (4)–(6) and (10)–(11). Given group
  bit budgets, they learn generators and companding parameters from
  layer reconstruction error.
- Chen, Shabanzadeh, Crnčević, Hoefler and Alistarh, [The Geometry of
  LLM Quantization: GPTQ as Babai's Nearest Plane Algorithm](https://arxiv.org/abs/2507.18553v4)
  (ICLR 2026), Theorems 4–5. The equivalence requires matching the
  processing orders. The absolute error bound assumes no clipping.
  Section 4.5 explains why the pivot order matters.
- Johann Birnick, [The Lattice Geometry of Neural Network Quantization:
  A Short Equivalence Proof of GPTQ and Babai's Algorithm](https://proceedings.iclr.cc/paper_files/paper/2026/hash/a6a6891cf1dfc64d664f086cf5976e93-Abstract-Conference.html)
  (ICLR 2026), §§2–3. A separate proof uses a QL decomposition.
  Theorem 3.1 bounds squared error by one quarter of the sum of
  squared Gram–Schmidt lengths.
- Dong et al., [HAWQ-V2: Hessian Aware trace-Weighted Quantization
  of Neural Networks](https://arxiv.org/abs/1911.03852v1) (2019 preprint),
  equation (2.11) and Figure 4. They weight squared perturbations by
  the mean Hessian eigenvalue of each layer and compare candidate
  precisions on a Pareto frontier against model size.
- Lifar, Savkin, Ordentlich and Polyanskiy, [WaterSIC: Information-Theoretically
  (Near) Optimal Linear Layer Quantization](https://proceedings.mlr.press/v306/lifar26a.html)
  (ICML 2026). Compare spectral water filling in
  [§3.1 with equation (12) and Theorem 3.3](https://arxiv.org/html/2603.04956v2#S3).
  PlainWaterSIC sets column spacings inversely proportional to Cholesky
  diagonal entries. For independent identically distributed Gaussian
  weights the rate gap is asymptotic. First let distortion tend to zero,
  then let the row count tend to infinity.
- Equitz and Cover, [Successive Refinement of Information](https://isl.stanford.edu/~cover/papers/paper94.pdf)
  (1991), Theorem 2 and p. 273. Optimal coarse and fine descriptions
  must admit a Markov coupling. The Gaussian squared-error result
  concerns long source blocks. Nested channel sets alone supply no code.
- Akramjit Singh Sandhu, [The Harder-Narasimhan Filtration of Training
  Dynamics](https://arxiv.org/abs/2612.20162) (2026, v1), Definition 2.5
  and Proposition 3.5. An additive charge on the Boolean lattice of
  spectral modes groups equal decay rates. Section 3.1 defines learned
  sets separately by thresholding residual energies along a trajectory.
- Kohli, Dhavala, Gupta and Gaur, [Lattice-Based Vector Quantization
  for Low-Bit Quantization-Aware Training](https://proceedings.mlr.press/v328/kohli26a.html)
  (2026). They study how dynamic range affects overload when training
  with block lattice projections and straight-through gradients.

## Information from overlaps

**28 December 2026.** [The research direction](doc/overlap-information.md)
asks which measurements jointly determine a target, such as a lattice
rank. See also [choosing observations](#choosing-observations).

- Paul L. Williams and Randall D. Beer, [Nonnegative Decomposition of
  Multivariate Information](https://arxiv.org/pdf/1004.2515#page=2),
  discuss XOR as an example of synergy. For two independent fair bits,
  each bit has zero mutual information with their XOR. An ambiguous
  sieve row can still rule out thousands of cutoffs. Joint recovery
  alone gives no measure of synergy.
- The [sieve comparison](#sieve-overlap-and-two-rh-arguments) gives
  the supports. The enumeration of 7,040 minimal supports and the
  extra reading at shifts 0, 3 and 6 are local experiments. The
  identity for three sets is inclusion–exclusion. See Gian-Carlo Rota,
  [Theory of Möbius Functions](https://doi.org/10.1007/BF00531932),
  §3, corollary to Proposition 5, for the general subset formula.

Two applications use the shortened Alpöge–Claude development at
[72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
The source links give the statements and existing proofs. The
alternative derivations in this repository are written arguments.

1. [Restrict before selection](doc/overlap-information.md#restrict-first-in-theorem-b).
   In [Rubinstein §13, step 4](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=46),
   the cost of restriction is summed after choosing the translates.
   Transfer the [spread bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L332-L364)
   to the allowed source by intersecting preimages. The [selection lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L475-L483)
   then gives [Theorem B](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L405-L453)
   directly on that source.
2. [Count common neighbors](doc/overlap-incidence.md). For
   [singular minors](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/PositiveType.lean#L148-L211),
   weighted incidence rows have a Gram matrix determined by scalar
   classes. This yields the norm bound needed in the [leading minor
   calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L327-L390).
   Positivity and the stabilizer bounds remain essential inputs.

[CCXXI's follow-up](doc/overlap-audit.md) checks both arguments
and keeps the near-isometry and second moment errors separate.
The resulting bound and the nullity estimates are local deductions
under the stated hypotheses. They are outside the cited Lean sources.

### Choosing observations

The [cutoff experiment](doc/cutoff-recovery.md) treats each possible
cutoff as one row of a table and each sieve measurement as one column.
The following comparisons separate established recovery criteria from
the arithmetic of these particular columns.

- **Partitions.** Claude Shannon, [The lattice theory of information](https://doi.org/10.1109/TIT.1953.1188572),
  distinguishes joint information from information available from
  either source alone. With finer partitions higher, the joint record
  is the join. The meet groups states connected by a chain of steps
  that each preserve at least one of the two readings.
- **Adding functions.** A. Kłopotowski and M. G. Nadkarni,
  [Shift invariant measures and simple spectrum](https://repository.ias.ac.in/92049/1/39-Pub.pdf#page=3),
  Theorem 2.9 and Remark 2.10, give the loop obstruction for sums of
  two coordinate functions. The [finite lattice version](doc/observation-lattices.md)
  keeps integer potentials and computes the quotient. For three
  coordinates the example uses the zero-or-two line condition of
  V. N. Potapov's [Multidimensional Latin bitrades](https://old.math.nsc.ru/~potapov/SMJ13.pdf).
  We use a nonbipartite unitrade to exhibit the parity obstruction
  for sums of pair functions. No priority claim for the support is intended.
- **Index.** Terence Chan and Raymond Yeung,
  [On a Relation Between Information Inequalities and Group Theory](https://doi.org/10.1109/TIT.2002.1013138),
  Theorem 3.1. Suppose the joint kernel of the additive readings has
  finite index. Sample uniformly on the lattice modulo that kernel.
  The joint entropy in bits is the base-two logarithm of the index. There is
  no uniform probability law on an infinite integer lattice.
- **Keys and targets.** Tobias Bleifuß et al.,
  [Discovering Functional Dependencies through Hitting Set Enumeration](https://doi.org/10.1145/3639298),
  §§4–5. For each pair with different targets, list the columns that
  distinguish it. Hitting every list gives a functional dependency on
  this table. If the target is the cutoff itself, an inclusion-minimal
  solution is a candidate key. Another key may use fewer columns.
- **Rough sets.** In the language of [Pawlak, §2.1](https://bcpw.bg.pw.edu.pl/Content/1721/PDF/PawlakOriginal.pdf#page=2),
  exact recovery means each target class has empty boundary. Compare
  [Skowron and Rauszer's discernibility matrices](https://doi.org/10.1007/978-94-015-7975-9_21)
  with [Janusz and Ślęzak's decision reducts](https://doi.org/10.1080/08839514.2014.883902).
  A decision reduct preserves all the distinctions the full table
  makes between different targets. If the table misses even one such
  pair, exact recovery fails.
- **Adaptive tests.** Daniel Golovin, Andreas Krause and Debajyoti Ray,
  [Near-Optimal Bayesian Active Learning with Noisy Observations](https://arxiv.org/pdf/1010.3091#page=4),
  §3. Their algorithm scores the expected weight of edges cut per unit
  cost. Once a result arrives, a pair disappears if *either* endpoint
  is ruled out, even if both predicted the same wrong answer.
- **Gluing.** Samson Abramsky and Adam Brandenburger,
  [The Sheaf-Theoretic Structure of Non-Locality and Contextuality](https://arxiv.org/pdf/1102.0264#page=5),
  §§2–4. Compatible assignments of values to overlapping sets of
  measurements glue uniquely as functions. Whether a cutoff realizes
  that tuple and whether all such cutoffs share one target value are
  two further questions.

### Excess entropy and observation lattices

[Which part of a hidden coset can a window reveal?](doc/research-directions.md#what-survives-a-restricted-view)
The [group entropy calculation](#choosing-observations) measures a
single reading. To get memory across readings, choose one random
coset and reuse it. [Chapter CCXXVI](doc/coordinate-excess-entropy.md)
works out the resulting coordinate views. The [published paper (v2)](https://certxiv.org/abs/certxiv:2612.00225v2)
relates the maximum loss to the semistability defects of the successive
quotients. See the [verification record](paper/README.md#coordinate-excess-entropy-and-the-canonical-filtration-of-a-euclidean-lattice)
for the scope of the Lean formalization.

- Pauli Rikula, [Syntaksin ja toiminnan päättelyn matematiikasta](https://www.finna.fi/Record/oy.9911728373906252),
  University of Oulu, master’s thesis in applied mathematics (2012,
  in Finnish). Definitions 3.6.6–3.6.7, pp. 31–32, give the entropy
  rate and excess entropy (*ylijäämäentropia*). Page 41 explains why
  longer windows expose structure and also need more samples.
  Compare §6.2.2, pp. 55–57, on local variation in estimated entropy
  rate, and p. 33 on choosing a model.

The numbers below refer to the thesis bibliography, pp. 67–69.

- **[8]** David P. Feldman, Carl S. McTague and James P. Crutchfield,
  [The organization of intrinsic computation](https://doi.org/10.1063/1.2991106),
  *Chaos* 18, 043106 (2008). [Equations (12)–(14)](https://arxiv.org/pdf/0806.4789#page=5)
  relate the information shared by past and future to the intercept
  of block entropy. Equation (14) matches thesis equation (3.38).
- **[13]** Peter Grünwald, [A tutorial introduction to the minimum
  description length principle](https://arxiv.org/abs/math/0406077)
  (2004), [equation (2.14)](https://arxiv.org/pdf/math/0406077#page=42).
  A two-part code charges for the model and the data given that model.
  The three bits in the 37-record example identify a coset once the
  checks are known. Specifying the checks is a separate coding cost.
- **[35], [34]** Ray J. Solomonoff, *A Formal Theory of Inductive
  Inference*, [Part I](https://raysolomonoff.com/publications/1964pt1.pdf)
  and [Part II](https://raysolomonoff.com/publications/1964pt2.pdf),
  *Information and Control* 7 (1964), 1–22 and 224–254.
  Part I relates prediction to descriptions of a sequence. Part II,
  §4.2, considers constraints between symbols. Our experiment fixes
  the observation law in advance.
- **[9]** Bent Fuglede and Flemming Topsøe, [Jensen–Shannon divergence
  and Hilbert space embedding](https://web.math.ku.dk/~topsoe/ISIT2004JSD.pdf)
  (ISIT 2004). The square root of the two-distribution divergence is a
  Hilbert space distance. Compare thesis §3.6.3 when measuring how two
  windows differ. This distance alone cannot certify a lattice inclusion.
- **[27]** Craig G. Nevill-Manning and Ian H. Witten,
  [Identifying Hierarchical Structure in Sequences](https://doi.org/10.1613/jair.374),
  *Journal of Artificial Intelligence Research* 7 (1997), 67–82.
  SEQUITUR builds a grammar from repeated phrases. A useful comparison
  is to reorder the same coordinates and see which repetitions survive.
- **[37]** Svante Janson, Stefano Lonardi and Wojciech Szpankowski,
  [On average sequence complexity](https://doi.org/10.1016/j.tcs.2004.06.023),
  *Theoretical Computer Science* 326 (2004), 213–227. Their statistic
  counts distinct contiguous substrings. Compare thesis §6.2.3 and
  ask whether equal substring counts can hide different projected indices.

### Arithmetic of repeated readings

[CCXXII](doc/short-separators.md) uses the [tied-roots paper](paper/tied-roots/tied-roots.tex),
especially Propositions 3 and 5b, Theorem 4 and §10. The paper
already gives the global density result, rational spacing, a segmented
inverse for one supplied fraction and eventual separation by a tied
query. The present search proposes the fractions themselves and
counts unresolved pairs. The new price calculation uses Theorem 4's
stronger bound on the number of ambiguous states.

- M. N. Huxley, [Exponential sums and lattice points III](https://doi.org/10.1112/S0024611503014485),
  abstract. We use the divisor exponent $131/416$ with an arbitrary
  positive exponent loss. The passage from divisor error to a common
  even quotient uses forward differences of $x/j$ on odd indices.
- D. Berkane, O. Bordellès and O. Ramaré,
  [Explicit upper bounds in the divisor problem](https://ramare-olivier.github.io/Maths/Divisors-mcom2535.pdf#page=1),
  Theorems 1.1–1.2. These supply numerical constants for the
  denominator and search intervals. Their error concerns the sum
  of all divisor counts, so the main term for the edge count loses
  one copy of the cutoff. The segmented scan through 20 billion
  uses the elementary scale estimate instead.

### Primitive slopes and large fibers

[CCXXIII](doc/primitive-slopes.md) combines the explicit bounds above
with coprime counts to remove the size restriction on the second row.
Its rational spacing argument comes from the earlier tied-roots paper.
For the [list-size moment](doc/large-fibers.md) the additional inputs are
as follows.

- A. Ivić and W. Zhai, [On the Dirichlet divisor problem in short
  intervals](https://arxiv.org/pdf/1209.0872#page=4), Theorem 1 (3.4)
  and Corollary 3.1, count separated large changes of the divisor
  error. One change per long fiber suffices here. Equation (2.5) is a
  conjecture, used only in the conditional comparison.
- X. Li and X. Yang, [An improvement on Gauss’s circle problem and
  Dirichlet’s divisor problem](https://arxiv.org/pdf/2308.14859#page=2),
  Theorem 1.2 and Definition 1.1. Substituting their pointwise exponent
  into the earlier pair estimate is separate from the moment argument.
- U. Feige, L. Lovász and P. Tetali, [Approximating min sum set
  cover](https://tetali.math.gatech.edu/PUBLIS/mssc_final.pdf#page=1).
  In the [one-block case](doc/primitive-slopes.md#3-a-decision-tree-from-the-ranks),
  leaving the block corresponds to first coverage. A residual singleton
  or a constant target also stops the clock. Knowing the joint ranks
  suffices for the uniform optimization because only one branch continues.

### Decisions and integer targets

Compare the [earlier reading list](#choosing-observations) with
[one row for a whole fiber](doc/observation-decisions.md).
Functional dependencies and rough-set discernibility identify the
pairs a collection must separate. They do not require the collection
to contain **one** test working on a whole fiber. Joint recovery
can occur with informative individual readings, unlike the independent
fair XOR example in information decomposition. Sheaf gluing asks
whether consistent local data extend. The sum of **integer functions**
on the attained records raises a different question, about the
image of an integral linear map.

- F. Cicalese, E. Laber and A. M. Saettler,
  [Diagnosis determination](https://proceedings.mlr.press/v32/cicalese14.html),
  study class targets with priced tests and simultaneous worst and
  expected cost guarantees. Compare the exact recursion on small
  tables with [Alkhalid, Chikalov and Moshkov, §4](https://www.scitepress.org/papers/2011/36549/36549.pdf).
  [Jia, Nagarajan, Navidi and Ravi](https://papers.neurips.cc/paper_files/paper/2019/hash/85f007f8c50dd25f5a45fca73cad64bd-Abstract.html)
  treat persistent noise with a prior. Our uncertainty sets allow
  any sequence of answers compatible with a fixed state. Only the
  deterministic examples use a mean price.
- D. I. Bernstein and C. O'Neill, [Unimodular hierarchical models
  and their Graver bases](https://arxiv.org/pdf/1704.09018#page=8),
  Proposition 4.2(2), identify the all-pairs model with three
  levels per variable as minimally nonunimodular. The matrix in
  [integer targets](doc/record-torsion.md) is the transpose of the
  pair-margin map restricted to attained cells. We count the
  minimum number of cells producing torsion and inspect the
  quotient and metric on a specified support. The established
  classification has a different notion of minimality.
- L. Venturello, [Balanced triangulations on few vertices](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v26i3p61),
  studies vertex counts with a coloring constraint, including the
  projective plane. The support census allows arbitrary complexes
  built from triples of differently colored vertices. It counts triangles.
  A. Newman, [Small simplicial complexes with prescribed torsion in
  homology](https://arxiv.org/abs/1707.09271), uses binary expansion
  to build torsion efficiently. Our addition chains count records with
  one ternary reading. Realization of torsion itself is classical.

The [small-support proofs](doc/record-torsion.md#two-nonunit-factors-first-occur-at-28)
use the two-dimensional Griesmer bound by counting projective lines.
See G. Solomon and J. J. Stiffler, [Algebraically punctured cyclic
codes](https://www.sciencedirect.com/science/article/pii/S001999586590080X)
for the finite-field generalization. The extra exclusions here use the
pair graph. For [graphs with cycles](doc/record-torsion.md#a-graph-with-cycles)
compare R. Bacher, P. de la Harpe and T. Nagnibeda,
[The lattice of integral flows and the lattice of integral cuts on a
finite graph](https://numdam.org/articles/10.24033/bsmf.2303/).
The integer potential differences are the classical cut lattice.
Projecting the record lattice supplies its specific edge weights.

### Measuring missing directions

The [updated audit](doc/overlap-audit.md#4-what-the-arithmetic-adds)
uses the same pinned shortened Alpöge–Claude sources as above.
The [identity estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L468-L507)
excludes the abstract equality example. The [local mass integral](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/FiniteShells.lean#L685-L698)
and [logarithmic parameter bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/FillingData.lean#L448-L455)
are earlier inputs to the proposed conditional estimate. The pinned
[energy proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/EnergyEstimate.lean#L300-L345)
uses coarser factors. The local rational Lean iteration does not
verify the substitution through those upstream proofs.

For the [ordered frame counts](doc/overlap-audit.md#5-removing-the-constant-part-of-incidence)
compare [Delsarte](https://doi.org/10.1016/0097-3165(78)90015-8)
and [Ravagnani, Theorem 31](https://arxiv.org/pdf/1410.1333#page=9)
on rank distributions. The weighted calculation here retains the
simultaneous stabilizers of the group action. The rank identities
come from counting subspaces. The scalar projection and positivity
bounds provide the inequalities. None of these comparisons establishes
priority or verifies the external RH development.

The [finite-horizon comparison](doc/overlap-audit.md#6-a-finite-budget-for-random-subspaces)
for independent projectors also follows by a limit in J. A. Tropp,
[User-friendly tail bounds for sums of random matrices](https://arxiv.org/pdf/1004.4389#page=11),
Lemma 3.4. The elementary argument gives a deterministic choice
at each step. The [distinct-place calculation](doc/overlap-audit.md#7-simultaneous-stabilizers-at-different-places)
uses the maximization inside the original
[fixer proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L449-L513).
The sharper conditional parameters are outside that source.

## Comparing at the selected rank

**29 December 2026.** [Journal v2](https://certxiv.org/abs/certxiv:2612.00210v2) · [Published PDF](https://github.com/kummahiih/python-lattice-filtration-equations/blob/87c6d396bdbb19a47c717451716e2ab17a9e35e3/paper/selected-rank/selected-rank.pdf)
The short comparison now comes first. Page 7 derives nonnegative
prime charges from the compact clearing certificate. Page 13 separates
the full builds from the journal replay and reduced checks. The
[updated manuscript](paper/selected-rank/selected-rank.pdf) records the later successful build
of the readable replacement through `Main` without the seven sign lemmas.
The [route to the proof](paper/selected-rank/README.md#start-with-the-ordered-sieve)
starts with the [ordered sieve](doc/sieve-family.md#keep-the-prime-test).
It solves a forward [category equation](paper/category-equations/README.md)
for a surviving row. The problem of reconstructing parents from agreement
probabilities is a separate inverse question. The [five period shifts](doc/orbit-overlap.md#3-a-lattice-from-whole-period-shifts)
turn the row calculation into a rank and a Gram determinant. The
[inclusion triangle](doc/shared-obstructions.md#execute-the-inclusion-triangle)
then distinguishes the number of new directions from the index paid
for them. Section 9 uses the same category equation on reduced residue
classes. Centering the translated hit counts gives the correction in
the weighted prime sum. The [verification project](https://github.com/kummahiih/grh-lean-selected-rank/blob/b738c6420e2011a7289d6441b3a15de5337eaa4b/PROOFS.md)
checks the arithmetic comparison subject to its stated inputs.

**28 December 2026.** The [manuscript](paper/selected-rank/README.md)
follows [#387](https://github.com/kummahiih/python-lattice-filtration-equations/pull/387)
and [#388](https://github.com/kummahiih/python-lattice-filtration-equations/pull/388).
See the [source comparison](research/upstream/editions.md) for what
changes in the two Lean editions. The point is to use the untwisted
determinant on the selected span *alongside* the completed comparison.
The resulting denominator for the cost of a missing direction is the
ambient dimension. The scalar equality case need not be arithmetic.

- [Rubinstein, version 1.5.15](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf),
  §§8–9 and 12–14, especially (9.14)–(9.17), and
  [Banks](https://arxiv.org/abs/2612.09198v1), Propositions 4.1 and 8.1.
  The mixed determinant and its two finite-place clearing factors
  already occur here. The last comparisons use a sign estimate.
- [Brox, determinant route](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-mathematical-extraction-2026-11-26.md),
  §§3–4, keeps the rank discrepancy in (4.2). His
  [complement calculation](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-global-budget-and-complement.md)
  §2 charges the missing directions and only needs the auxiliary images
  to span the quotient. His [partial-rank proposal](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-partial-rank-comparison.md)
  would also replace the arithmetic comparison. See the
  [transport note](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-terminal-comparator-transport.md)
  for the difference between a linear identity and integral estimates.
- [Holtz](https://arxiv.org/abs/2612.03144v1), Proposition 5.1 and
  (7)–(12), treats arbitrary rank with additional signed estimates.
  The observation about selecting columns on p. 6 does not by itself
  give the precise threshold used in the original Theorem C.
- [Nelson, GRH 5, Theorem 5.4.3](https://ultronozm.github.io/grh-workbook/tag/227E.html)
  gives the untwisted Gram bound itself.
  [GRH 7](https://ultronozm.github.io/grh-workbook/20261126T030100--a-twist-for-each-prime__workbook.html),
  Problem 7.3.7, gives a model for the zero lower bound.
  [GRH 42](https://ultronozm.github.io/grh-workbook/20261126T031100--theorem-c-and-the-main-inequality__workbook.html),
  Problems 42.1.4–5, uses the sign. See also
  [Rozsavolgyi with Claude](https://aleph1.fr/maths/rh-grh/synthese_en.html),
  Workshop 5, for the scalar obstruction.

These precedents and the two earlier chapters preclude attributing
novelty to the product formula, the general idea of comparison at
partial rank or the reserve argument in isolation. The note records
the precise combination and its limits. It makes no priority claim.

## The selected rank and common classes

**28 December 2026.** [CCXXV](doc/gram-floor.md) uses the readable
and compact sources at [the same revision](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
For the current argument the most useful comparison is between
the proofs of the lower bounds, before they round the cost of
completing a basis.

- [Readable pairing, index and height](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L444-L509)
  and [the final application](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L156).
  The height estimate for a Gram determinant already works for an
  incomplete list. Specialize it once more with no auxiliary vectors.
- [Compact determinant](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L124-L149)
  and [the last comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L121-L145).
  Here the determinant lemma expects a basis. Restrict its domain
  to the selected span and use the same lift at every place. The
  nontrivial volume comparison remains a full-space calculation.
- [Readable flag propagation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L915-L1037)
  and [compact flag construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/BoxPartition.lean#L184-L212)
  supply the transvections for the [common-vector test](doc/frame-separation.md).
  The new use of the two opposite shears requires an eigenvector
  for both groups. A nonzero inner product does not suffice.

The determinant and character arguments use familiar product
formula and elementary group calculations. The proposed changes
concern their use in this proof. No priority claim or independent
verification of the two complete developments is intended.

## Rank and relative index

**28 December 2026.** [CCXXIV](doc/shared-obstructions.md) studies
a list of rational rows twice. After clearing a common denominator
$q$, the same integer list gives rational rank and, by reduction
modulo $qL$, a subgroup of a finite module. The quotient of this
module by the chosen list determines the obstruction order by
division. The embedded subgroup determines future intersections.

- A. Fink and L. Moci, [Matroids over a ring](https://arxiv.org/pdf/1209.6571),
  §2 and the discussion of realizations. Taking successive module
  quotients is established machinery. The arithmetic multiplicity
  obtained from torsion in a free ambient quotient differs from the
  order of a subgroup of the fixed finite module above.
- Fink and Moci, [Polyhedra and parameter spaces for matroids over
  valuation rings](https://arxiv.org/pdf/1707.01026#page=5),
  describe the minimum residual length after removing a given
  number of generators. The largest-factor bound in §1 is its
  elementary finite-group counterpart. The paper connects these
  invariants to valuated matroids. A specification of just rational
  basis weights would lose the cost of dependent observations.
- P. Zanardo, [Multiplicative invariants and length functions over
  valuation domains](https://doi.org/10.1216/JCA-2011-3-4-561),
  gives the cyclic quotient formula with an infimum over the ideal.
  The determinant argument in §3 keeps actual witnesses, because
  an infimum can fail to be attained.
- L. A. Wolsey, [An analysis of the greedy algorithm for the
  submodular set covering problem](https://doi.org/10.1007/BF02579435),
  treats additive costs. R. Iyer and J. Bilmes,
  [Submodular optimization with submodular cover and submodular
  knapsack constraints](https://arxiv.org/pdf/1311.2106#page=9),
  §4.1, treat submodular costs. Our conclusion is an absolute
  allowance from a local price condition. It gives no approximation
  guarantee relative to an optimum. The worst embedding can break
  submodularity even for a trivial twist.
- P. R. Halmos, [Two subspaces](https://doi.org/10.1090/S0002-9947-1969-0251519-5),
  Theorem 2, supplies the two-projection geometry behind the
  [pair correction](doc/projection-defect.md). Compare the Tropp
  bound above. The propagation argument uses the order of the
  eigenvalues of the mean residual operator.

[Rubinstein v1.5.15](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=37),
§§9 and 12–14, explains the uniform local index, height and
covolume comparison. Keep the arithmetic lower bound in §14.
Compare the readable [selection and index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L342-L446)
with the compact [spread potential](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L90-L112)
and [simultaneous fixer inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L220-L257).
The compact proof already incorporates ramification before selection.
The relative selection bound, [accounting at individual primes](doc/index-allowance.md)
and [identity at one place](doc/fixer-audit.md) are deductions to
test against those sources. No priority claim is intended.

## Sieve overlap and two RH arguments

**27 December 2026.** [CCXX](doc/orbit-overlap.md) asks what can
be explained using one six-site example. The two connections have
different strengths. For the shortened Alpöge–Claude argument the
same projection inequality applies directly. For the OpenAI argument
we change the evaluation points and work through its introductory
integer example.

### From overlaps to enough independent vectors

- Pauli Rikula, [Quantum Error Correction on Least-Prime-Factor
  Supports, v4](https://certxiv.org/abs/certxiv:2612.00131v4).
  [§§9–11, especially pp. 10–11](https://certxiv.org/pdf/certxiv:2612.00131v4.pdf#page=10)
  give the sites, the minimum period counts and the Vandermonde
  proof of full error Gram rank. The [v4 proof project](https://github.com/kummahiih/quantum-sieve-verification/tree/723a530f8e72829809d457c7481656d7cbb1c451)
  covers the paper’s theorems. Our [earlier replay](paper/quantum-sieve/README.md)
  preserves v3. The extra whole-period shifts and the two supports
  with equal intersection counts are experiments in CCXX.
- Michael O. Rubinstein, [An outline of the shortened proof of the
  Riemann hypothesis, v1.5.15](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=46),
  §13, equations (13.2)–(13.3) and part (4). The estimates for the
  second moment and the dimension cancel a common mass factor.
  A projection onto the span already built tells how to choose
  another translate.
- [FewTranslates.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L263-L326),
  `sq_sum_hilbertSchmidtNorm_orthoProj_comp_le` and
  `isSpread_of_second_moment`. Here the finite group acts unitarily.
  [SpanningTheorem.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L251-L303)
  supplies a near-isometry and the required second moment for the
  scaled Poincaré map. See how the result is used in
  [ShortAndEnough.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L448).
  The sieve example explains the selection step. Its finite residue
  counts cannot supply the automorphic estimates.
- Donald A. Dawson and David Sankoff, [An inequality for
  probabilities](https://doi.org/10.1090/S0002-9939-1967-0211424-0)
  (1967). For a uniform site, take membership in each translate as
  an event. In [Yang, Alajaji and Takahara, §2.1.1](https://arxiv.org/pdf/1710.07576#page=7)
  the two inputs become $\theta_1=M_1/N$ and
  $\theta_2=(M_2-M_1)/(2N)$. This gives the integer bound in CCXX
  after multiplication by the register size $N$. The integrality
  improvement concerns coordinate projections. General squared
  Hilbert–Schmidt overlaps need not count intersections.

### From phase nodes to integer nodes

- OpenAI, [The extended Riemann hypothesis for Dedekind zeta
  functions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf),
  11 December 2026, [§2.1 and its limitation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L546-L585).
  The phase nodes used for quantum recovery give independence over
  the complex numbers. Evaluating instead at the integer site labels
  gives a lattice on which a prime-dependent change of basis preserves
  every degree prefix. The [reading guide, pp. 1–3](https://www.math.uwaterloo.ca/~mrubinst/openai_erh/openai-rh-guide.pdf)
  explains why the full argument needs arithmetic tensor estimates.
  The [formal statements](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/384.md)
  include classical RH as well as the number-field result.

**Evidence.** [Sutherland’s checks](https://math.mit.edu/~drew/shortgrh/)
cover the shorter Lean release at `72fead10`.
[Rubinstein’s checks](https://www.math.uwaterloo.ca/~mrubinst/openai_erh/)
cover the separate OpenAI release. The
[Clay Mathematics Institute update of 23 December](https://www.claymath.org/news/millennium-prize-problems-update-2/)
distinguishes formal verification from the work of human understanding.
We inspected the linked statements and arguments without replaying
either external RH project. The [local Lean proofs](lean/README.md#ccxx--period-overlaps)
concern finite multiplicities and two explicit unions.

## Alpöge / Claude / Anthropic — GRH and arithmetic lattices

- Levent Alpöge, with Claude, [original proof remarks](https://alpo.ge/remark.pdf);
  Luke Sernau and colleagues at Anthropic, [Lean 4 GRH research artifact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/README.md)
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

## Hidden positions in words

[CXCVII](doc/word-origins.md) studies exact counts of scattered
subsequences. It translates a shared hidden position into a Gram
matrix of probability roots and studies the resulting filtration.

- Michel Rigo and Pavel Salimov, [Another generalization of abelian
  equivalence](https://doi.org/10.1016/j.tcs.2015.07.025), 2015.
  Their binomial equivalence compares multiplicities through a given
  length. The earlier [Simon chapter](doc/simon-congruence.md)
  compares which subsequences occur.
- Johan Chrisnata and coauthors, [On the Number of Distinct k-Decks.
  Enumeration and Bounds](https://par.nsf.gov/servlets/purl/10191056),
  Section V, Lemma 12, restating Manvel and coauthors, [Reconstruction
  of sequences](https://doi.org/10.1016/0012-365X(91)90026-X), Lemma 13.
  Grouping each b by the number of earlier a’s gives the classical
  count for a single b between runs of a’s. The mixed entry for
  `aba` is a special case.
- Pamela Fleischmann, Marie Lejeune, Florin Manea, Dirk Nowotka and
  Michel Rigo, [Reconstructing Words from Right-Bounded-Block Words](https://arxiv.org/abs/2001.11218),
  Section 3, equation (2). Their counts of a run of a’s followed by b
  sum binomial coefficients over hidden positions. Our independent
  samples allow repeated positions, which produces powers instead.
  Removing repeats explains the diagonal correction in the chapter.

These references establish context for the counting identities. We
make no claim of priority for the observer model or for the threshold.

## Subtraction and selection roots

[CXCVIII](doc/discard-roots.md) works with the actual
[operator implementation](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/term.py).
Compare the [ordinary state law](doc/categorical-foundations.md),
[formula synthesis](doc/formula-synthesis.md) and
[repeated variables](doc/exact-equations.md).

- Peter Jeavons, David Cohen and Marc Gyssens,
  [Closure Properties of Constraints](https://www.lix.polytechnique.fr/~richoux/teaching/Jeavons-Cohen-Gyssens-97%20-%20Closure%20Properties%20of%20Contraints.pdf),
  Proposition 5.4. Majority closure lets one reconstruct a relation
  from binary projections. The chapter gives the induction explicitly.
- Parikshit Gopalan, Phokion G. Kolaitis, Elitza Maneva and
  Christos H. Papadimitriou, [The Connectivity of Boolean Satisfiability](https://users.soe.ucsc.edu/~kolaitis/bio11/papers11/siamjc09.pdf),
  page 2334. Boolean majority closure characterizes relations definable
  by conjunctions of clauses with at most two literals.
- Soohak Choi, Hyun Kwang Kim and Dong Yeol Oh,
  [Structures and lower bounds for binary covering arrays](https://arxiv.org/abs/1111.0587),
  Definition 2.5 and Theorem 3.6. The probe schedule uses the standard
  construction and the classical bound of Katona and of Kleitman and Spencer.

The chapter translates these results to an ordinary category expression
with one flat input. Its observations include all directed arrows and
both ports. The bound counts probes and makes no running time claim.

## Words for filtrations

[Chapter CC](doc/filtration-words.md) uses the graph of prerequisites
from [CXCIX](doc/filter-arrows.md). For the underlying graph problem
see A. V. Aho, M. R. Garey and J. D. Ullman,
[The Transitive Reduction of a Directed Graph](https://doi.org/10.1137/0201008),
SIAM Journal on Computing 1 (1972), Theorem 2
([reading copy](https://www.cs.tufts.edu/comp/150FP/archive/al-aho/transitive-reduction.pdf)).
Their reduction replaces each nonsingleton strongly connected component
by a cycle and uses a reduced graph between components. They consider
positive-length paths. For our prerequisite test a vertex always
requires itself, so loops have no effect.

The chapter specializes to ordered blocks, spells the cycles and
connecting arrows as one word, and uses the missing labels of each
solution to construct a finite probability experiment. No priority
claim is made.

## Sieve equations, alternating cycles and short witnesses

[CCIV](doc/category-equation-roots.md) gives the representability
criterion. [CCV](doc/component-roots.md) implements it from a feasible
assignment. The [research draft](paper/sieve-certificates/README.md)
asks how many children need to vary in a counterexample to majority
closure. Its bound concerns exact named totals, on the given incidence
bits, with no auxiliary variables.

### Checksums with an ordinary equation for each trusted tag

The [checksum construction](paper/sieve-certificates/README.md#try-a-checksum)
fixes a reliable tag first and checks the raw subset with one equation.
Its lower bound concerns that restriction. Ordinary checksums have more
freedom, particularly when errors are isolated.

- Mike Behrisch, Miki Hermann, Stefan Mengel and Gernot Salzer,
  [Minimal Distance of Propositional Models](https://arxiv.org/abs/1502.06761v2),
  Proposition 48. Their algorithm for a fixed bijunctive relation
  uses equivalent literals to compute minimum distance. The draft asks
  for a partition of the entire cube into such classes and allows a
  downward-closed family of forbidden error supports.
- Reynald Affeldt, Jacques Garrigue and Takafumi Saikawa,
  [A Library for Formalization of Linear Error-correcting Codes](https://doi.org/10.1007/s10817-019-09538-8),
  Section 3.3. Relative XOR checks are the standard parity checks of
  repetition codes. Normalizing by the tag then voting is repetition
  decoding. The draft optimizes the grouping and constructs an equation
  whose roots are exactly the corresponding coset.
- S. F. Assmann, D. S. Johnson, D. J. Kleitman and J. Y.-T. Leung,
  [On a dual version of the one-dimensional bin packing problem](https://doi.org/10.1016/0196-6774(84)90004-X),
  *Journal of Algorithms* 5 (1984), 502–525. Maximizing the number of
  disjoint groups meeting a weight threshold is bin covering. The draft
  proves a three-bound formula for the special weights 4 and 6 supplied
  by the sieve Gram diagonal. The general optimization problem is harder.

These comparisons establish overlap with earlier work. They leave priority
for the exact bounds open.

### Circular bursts and balanced positions

[CCVII](doc/circular-checksums.md) asks how many reliable tag bits are
needed when a category equation checks a circular record. Windows may
overlap and scattered bits may fail during the same event. The question
includes designing several disjoint groups simultaneously.

- J. D. Bridwell and J. K. Wolf,
  [Burst Distance and Multiple-Burst Correction](https://doi.org/10.1002/j.1538-7305.1970.tb01806.x)
  (1970). With no scattered errors, the number of circular windows
  required to cover a difference is the cyclic burst weight.
  A. Abiad, L. Peters and A. Ravagnani,
  [The Eigenvalue Method in coding theory](https://doi.org/10.4153/S0008414X25101600),
  Definition 5.2 and equation (5.2), give the metric and a Singleton
  bound. The equal-page family in CCVII attains this bound.
- M. P. Dobson, V. Leoni and M. I. Lopez Pujato,
  [Efficient algorithms for tuple domination on co-biconvex graphs and web graphs](https://arxiv.org/abs/2008.05345),
  Theorem 4. For one burst the complementary window must contain
  at least one more group member than the number of extra flips.
  When the complement has odd length it is a closed neighborhood in
  a power of a cycle. Their minimum tuple dominating set gives the
  same single-group size in this case.
- A. De Luca and G. Fici,
  [Some Results on Digital Segments and Balanced Words](https://arxiv.org/abs/2211.09417),
  Definition 17 and Proposition 18. The construction by periodic floor
  differences is an instance of a circularly balanced word. In CCVII a
  fixed storage budget can require a second set of positions to handle
  several possible window counts at once.
- L. R. Bahl and R. T. Chien,
  [Multiple-burst-error correction by threshold decoding](https://doi.org/10.1016/S0019-9958(69)90489-6)
  (1969), study threshold decoding for cyclic product codes. The
  majority decoder in CCVII acts on each group after removing a
  trusted reference.

These precedents cover the metric, some individual support bounds
and classical decoding ideas. The exact cost with a single equation
per tag and the simultaneous layout for a fixed span are the claims
to compare further. This search does not establish priority.

### Majority closure and exact checking

[CCIV](doc/category-equation-roots.md#from-a-root-set-to-a-checksum)
and [CCVII](doc/circular-checksums.md#why-arbitrary-equations-obey-a-group-bound)
use an exact root set on the original bits. Several relevant bounds
already follow from the literature once that restriction is recognized.

- H.-J. Bandelt and V. Chepoi, [Metric graph theory and geometry,
  a survey](https://www.math.ucdavis.edu/~saito/data/LapEig/bandelt-chepoi-metric-graphs-survey.pdf#page=7),
  Propositions 2.4–2.5. In a median-stable Boolean family the adjacent
  pairs in the median graph change one class of linked coordinates.
  Median stability is equivalent to definability by a 2-CNF formula.
  This accounts for both the linked-column lemma and the role of
  binary constraints. CCVII gives a direct proof on records.
- M. Couceiro, J.-L. Marichal and B. Teheux,
  [Conservative median algebras and semilattices](https://arxiv.org/pdf/1405.0935#page=10),
  Corollary 5. A majority-preserving map on a full Boolean cube has
  constant or signed-coordinate outputs. At the puncturing bound the
  inverse of a bijective projection preserves majority, so this also
  gives the signed copies used in CCVII. A sliding projection must
  retain the departing bit, possibly complemented.
- R. Paturi, P. Pudlák and F. Zane,
  [Satisfiability Coding Lemma](https://doi.org/10.1109/SFCS.1997.646146),
  Lemma 2. For single-flip detection all solutions of the tag's 2-CNF
  are isolated. Their bound gives at most $2^{c/2}$ solutions, hence
  at least $\lceil c/2\rceil$ tag bits.
- I. Tamo and A. Barg, [Bounds on Locally Recoverable Codes with
  Multiple Recovering Sets](https://arxiv.org/pdf/1402.0916#page=1),
  Theorem 1.2, equation (3). At minimum Hamming distance $d\ge2$,
  each varying coordinate in this model has at least $d-1$ disjoint
  singleton recovery sets, one per other linked bit. Removing fixed
  coordinates, locality one gives rate at most $1/d$. Counting
  linked groups directly also gives the integer rounding.
- E. Ben-Sasson, O. Goldreich and M. Sudan,
  [Bounds on 2-Query Codeword Testing](https://people.seas.harvard.edu/~madhusudan/papers/2003/ltc2q-conf.pdf#page=9),
  Theorem 4.1. Their binary tester uses local predicates and a
  proximity guarantee. A word close to the code may evade the test.
  The tag model demands exact acceptance and partitions all words.

### When the puncturing bound is sharp

The closest coding precedent for [CCVII, Theorem 4](doc/circular-checksums.md#the-circular-classification)
is the equal-page code itself. The classification asks which partitions
remain possible when every class must be a set of ordinary roots.

- L. J. García Villalba, A. L. Sandoval Orozco and M. Blaum,
  [On multiple burst-correcting MDS codes](https://doi.org/10.1016/j.cam.2014.12.022),
  *Journal of Computational and Applied Mathematics* 295 (2016),
  170–174. Lemma 1.1 gives the extended Reiger bound for linear
  codes. Lemma 2.1 gives exactly the repeated-page code obtained
  after removing the tag reference. The second matrix after that
  lemma and the seven-bit example following Theorem 2.1 both fail
  majority closure. [CCVII replays both](doc/circular-checksums.md#what-changes-with-an-unrestricted-checker).
  One rules out unrestricted uniqueness and the other separates the
  optimum costs. Their Theorem 2.1 bounds dimension in a large-distance
  regime. It does not impose a category equation.
- [Das and Haokip](https://doi.org/10.1016/j.cam.2022.114240),
  *Codes with burst distance and periodical burst errors* (2022),
  Section 4. XORs across blocks and voting also occur in their
  periodic burst setting. Here each window can start independently
  and the check information is stored separately.
- H. D. L. Hollmann and L. M. G. M. Tolhuizen, [Optimal codes for
  correcting a single wrap-around burst of erasures](https://arxiv.org/pdf/0712.2182#page=4),
  Theorem 2.6. A binary matrix with every $B$ consecutive cyclic
  columns independent gives an unrestricted $B$-bit syndrome for
  a known window of erasures at any length. This provides a baseline
  for the loss due to majority closure, even without scattered flips.
- B. Bollobás, D. Pritchard, T. Rothvoß and A. Scott,
  [Cover-Decomposition and Polychromatic Numbers](https://people.maths.ox.ac.uk/scott/Papers/coveringsjournal.pdf#page=2).
  Taking the complements of maximal allowed supports gives the
  hyperedges. Safe groups are transversals, so their maximum disjoint
  packing is exactly the polychromatic number. The tag cost is the
  length minus this parameter.
- M. Axenovich, J. Goldwasser, B. Lidický, R. R. Martin, D. Offner,
  J. Talbot and M. Young, [Polychromatic Colorings on the Integers](https://math.colgate.edu/~integers/t18/t18.pdf#page=10),
  *Integers* 19 (2019), A18, Theorem 6 in the published numbering.
  For translates of one survivor mask, the maximum possible color
  count is attained exactly when the mask tiles the group. In
  particular an interval of length $D$ must divide the circumference.
  [CCVII gives a common complement test](doc/circular-checksums.md#several-translated-survivor-masks)
  for several masks and checks the additional constraints imposed
  by separated windows and scattered positions.

### Burst or scattered errors

[CCVIII](doc/alternative-faults.md) treats a list of alternative
faults. The same record and same trusted tag must work for all entries.
For a fixed code the need to test differences between errors of
**different** types has direct precedent.

- W. Zhou, S. Lin and K. Abdel-Ghaffar,
  [Burst or random error correction based on Fire and BCH codes](https://ita.ucsd.edu/workshop/14/files/paper/paper_1847.pdf),
  ITA 2014, Section III, conditions 1–3. For a burst or up to $t$
  scattered changes they require protection against two bursts,
  $2t$ changes and the mixed burst plus $t$ changes. They trace the
  criterion to earlier work. CCVIII uses the same ambiguity test
  for each pair of profiles, adding known erasures only once.
- M. Fujisawa, S. Maeda and S. Sakata, [Compound-Error-Correcting
  Codes and Their Augmentation](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_7_1813/_p),
  IEICE E86-A (2003), 1813–1819. A weighted combination of error
  types can account for bursts of several lengths. The common-width
  assumption in CCVIII permits an exact simultaneous packing and
  cannot simply be dropped.

**What remains to compare.** The cross condition alone gives no
optimal partition into root sets. The claims to check are the exact
common-span storage formula under that restriction, the linear
construction and two-count decoder, and the separate minimum under
strict nearest Hamming decoding. The gap is proved for an unbounded
family. It does not compare the construction with unrestricted codes
at all lengths.

**Search scope, 23 December 2026.** The follow-up covered web-indexed
journal papers, arXiv full text, proceedings and references in the
burst-code literature. Search terms included interleaved repetition,
burst MDS, wrap-around erasures, burst or random errors, compound
errors, polychromatic colorings of translates, median homomorphisms,
isolated 2-CNF solutions and multiple recovery sets. The sources
identify exact precedents for several ingredients. The search found
no single source establishing the full pair of storage and decoding results in
this model. This targeted search cannot establish priority.

### How much of the algorithm was already known?

- Pauli Rikula, [Reconstructing Ordered Prime Sieves from Stationary
  Random-Walk Agreements](https://certxiv.org/abs/certxiv:2612.00128v3),
  Appendix B. This supplies the one-active-prime-parent model. The
  collection draft and compiler already contain the component count,
  the orthogonal switches and the majority construction.
- Jean-Charles Régin, [Generalized Arc Consistency for Global Cardinality
  Constraint](https://www.aiinternational.org/Papers/AAAI/1996/AAAI96-031.pdf),
  AAAI 1996, Corollary 2. Variables are children, values are parents and
  equal lower and upper capacities give the prescribed counts. Residual
  strong components identify supported values given a feasible flow.
  Support of individual incidences leaves open which can change together.
- Nanao Kita, [The Dulmage–Mendelsohn Decomposition for b-Matchings](https://arxiv.org/abs/1606.08246),
  Lemma 6.6 and Theorem 6.7. A feasible assignment saturates capacities
  one on children and the prescribed totals on parents. Linear-time
  decomposition from a supplied maximum matching has direct precedent.
- Anna Palbom, [Complexity of the directed spanning cactus problem](https://doi.org/10.1016/j.dam.2004.08.006),
  *Discrete Applied Mathematics* 146 (2005), Definition 1. Within each
  nontrivial strong component of the **uncontracted incidence graph**,
  the edge-disjoint cycle criterion is exactly directed cactus recognition.
  Finding a spanning cactus by choosing a subgraph is a different task.
  After contraction, two outgoing arcs with one child label can share
  the chosen incidence even if they are different arcs.
- [UVa 10510, Cactus](https://onlinejudge.org/external/105/10510.pdf)
  asks the directed recognition question. An [informal 2020 solution](https://www.luogu.com.cn/article/4f69zcwd)
  already discusses the exclusion of forward and cross arcs. For an
  undirected comparison, René Brandenberg and Paul Stursberg,
  [Extremal Solutions for Network Flow with Differential Constraints](https://doi.org/10.1007/s10957-025-02792-4),
  Proposition 3.2, mark DFS cycles until the first repeated edge.
  These precedents limit any claim about the traversal itself.
- Jørgen Bang-Jensen and Gregory Z. Gutin, [Digraphs](https://doi.org/10.1007/978-1-84800-998-1),
  second edition, Theorem 1.5.3. Strong semicomplete digraphs are
  vertex-pancyclic. A directed four-cycle and its two chords already
  yield overlapping triangles. The paper gives a direct linear search
  retaining the child labels and handles parallel copies separately.
- Peter M. Gibson, [A bound for the number of tournaments with specified
  scores](https://dblp.org/rec/journals/jct/Gibson84), *Journal of Combinatorial
  Theory, Series B* 36 (1984), 240–243. The six variable children in the
  sharp example give a tournament on four labelled vertices with sorted
  scores 1, 1, 2, 2. Its four realizations are an equality case of
  Gibson's bound for strong score vectors.
- H. J. Ryser's triangle-reversal theorem, stated as Theorem 1 in
  [Guiduli, Gyárfás, Thomassé and Weidl](https://people.cs.uchicago.edu/~laci/students/guiduli.dir/barry-tournaments.pdf),
  connects tournaments with the same labelled scores. Join two rows of
  the draft's six-column table when a triangle reversal connects them.
  The resulting interchange graph is a square. Nevertheless the vote
  on the actual child choices leaves the fibre. Abstract adjacency
  alone cannot certify closure in the given coordinates.
- Andreas Paffenholz, [Faces of Birkhoff Polytopes](https://arxiv.org/abs/1304.3948),
  discussion following Lemma 4.3. Two perfect matchings give a cubical
  minimal face via their alternating cycles. The sieve question concerns
  an entire fibre, allows parent capacities above one and keeps the
  original coordinates. See also the [majority and binary projection
  references](#subtraction-and-selection-roots) above.
- Jonathan Sondow, [Ramanujan Primes and Bertrand's Postulate](https://arxiv.org/abs/0907.5232),
  records the fourth Ramanujan prime, 29. It supplies four large active
  primes for the construction at all sufficiently large cutoffs.

### Scope of the literature check

On 22 December 2026 the search covered web-indexed papers, primary
manuscripts and arXiv full text. Search terms included global cardinality
filtering, flexible b-matchings, directed cacti, arc-disjoint cycles in
semicomplete digraphs, tournament scores and interchanges, cubical
matching faces, bijunctive relations and
majority closure of prescribed-degree assignments.

The sources above account for substantial parts of the algorithm.
The search located no external treatment combining the sieve
compiler with a sharp bound on the number of varying children in a
majority witness and its exact cutoff set. The search cannot establish
priority. The five-child guarantee is for the draft's
specialized construction. CCV's general DFS can return longer cycles.
