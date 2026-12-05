# Research continuation prompt

Checkpoint: 2026-12-04. Read [AGENTS.md](../AGENTS.md), the live main
branch, and its latest CI before starting. This is a research context
and verification guide, not authorization to run experiments or publish
without a user request.

The active library explores exact lattice geometry, symbolic category
equations and their applications. See the [categorized examples](../README.md#research-and-worked-examples-for-human-reasoning)
for the full chapter index (I–LXXXVIII).

## Current research directions

### Symbolic lattice geometry

- [LXXX — Lazy incidence lattices](lazy-lattice.md): exact metric,
  restrictions, signed relations and primitive line quotients without
  constructing the expanded Gram matrix.
- [LXXXI — Symbolic generator groups](symbolic-group-lattice.md):
  Cartesian blocks, factored determinants, signed quotient metrics,
  and complete bipartite shortest-vector formulas.
- [LXXXII — Symbolic cuts and signed equations](symbolic-cuts.md):
  every shortest vector is ternary for the positive-regularized,
  nonnegative equal-magnitude pair-feature metric. A singleton or
  signed whole-group assignment attains the minimum. Bipartite
  original and projected minima reduce to exact group cuts;
  odd components use a support lower bound and budgeted exact
  signed search. The full incidence-kernel quotient is componentwise:
  a primitive signed line for each nontrivial bipartite component,
  zero for odd components, and a coordinate block for isolated
  generators. Determinants, quotient metrics and witnesses remain
  symbolic. Billion-rank benchmarks and independent controls are
  recorded in the chapter.

Open questions: identify novel results relative to existing
graph-lattice minimum-cut algorithms and conventional symbolic
signless Laplacian/equitable-block representations; investigate
more efficient exact signed optimization and dynamic quotient updates.
No general polynomial-time signed SVP or advantage over an equally
compressed graph representation has been established.

### Geometric operations and materials

- [LXXXIII — Turning and scaling](geometric-terms.md):
  exact coordinate transformations in arbitrary dimensions; a
  separate geometric simplifier and independent-basis lattice
  interpretation. [Illustrated examples](geometric-examples.md).
- [LXXXIV — Crystals](crystal-operations.md): displacement, reflection,
  site labels, symbolic periodic repetition and finite category
  patches. [Illustrated examples](crystal-examples.md).
- [LXXXV — Canonical crystal filtrations](crystal-filtration.md):
  certified exact rational Gram solver through rank three using
  primal/dual shortest vectors and canonical polygon vertices.
  Ideal CsCl, reported rutile and graphite cells give ranks
  (0,3), (0,1,3), (0,2,3) respectively. Reciprocal stages reverse.
  The hexagonal aspect-ratio threshold is (c/a)^4 = 3/4.
- [LXXXVI — Quasicrystals](quasicrystals.md): exact octagonal and
  pentagonal rank-four cut-and-project models, finite labeled terms,
  acceptance windows and reproducible SVG. Irreducible rational
  rotation symmetry proves parent semistability for arbitrary
  positive physical/internal plane weights. The real-plane split
  is not an integral lattice flag.

- [LXXXVII — Parent filtration walls and acceptance windows](quasicrystal-transitions.md):
  exact correlated-pair metrics in arbitrary rank, all-rank minima by
  orthogonal-sum convolution, a broken-rotation semistability interval,
  independent exact window dilation/translation controls, and rational
  commensurate deformations of the actual projection lattice.
  Neither the auxiliary metric nor the rational deformation is a
  calibrated physical strain model.

Possible next investigations, if requested: calibrated superspace strain,
non-block parent deformations (including A4), window covariograms,
reciprocal geometry, coincidence lattices, and comparisons with measured
crystal structures. Distinguish
the supplied translation lattice from the atomic motif and from the
maximal translation symmetry. A geometric descriptor does not predict
chemical stability, forces or material properties without independent
physical evidence. The two quasicrystal models are ideal point sets,
not measured atomic structures; their symmetry certificate is not a
general rank-four solver.

### Music and composition

- [LXXXVIII — Geometric equations as music](geometric-music.md): exact beat/pitch/duration endpoints, labeled voices, affine motif transformations and an irrational mechanical-word rhythm. MIDI quantization is explicit; WAV retains microtonal frequencies. Connection edges are not additional notes. No new dependencies. Future work: graph-aware music, canonical metric filtrations and voice leading.

## Selective Paper 1 geometry salvage — completed

Authorized direction: extract self-contained classical mathematics into
reusable geometry APIs and executable chapters. This does not reopen
the archived whole-paper translation or MDL experiments. Review source
statements and existing APIs before each increment; chapter numbers
after LXXXIX are provisional.

- [x] LXXXIX — [Exact basis construction and orthogonal geometry](basis-construction.md)
  (Appendix A.1): saturated prefix basis, exact Gram--Schmidt,
  size reduction and typed basis certificate; integrated at 49969ad96bd1
  after [CI 47526261817](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47526261817).
- [x] XC — [Orthogonal lattice decomposition and symbolic direct sums](orthogonal-decomposition.md)
  (§33.1 and §2): integral orthogonal projector certificates, finest
  coordinate blocks, factored repeated sums with sparse norms, duality
  and bounded expansion. No intrinsic decomposition discovery; integrated
  at 680d73bbfc50 after [CI 47527731830](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47527731830).
- [x] XCI — [Tensor geometry and Barnes–Wall lattices](tensor-geometry.md)
  (§41.4–41.5): factored integer tensor products, exact bases for both
  quadratic-ring slices, subset transforms, inverse Gram and normalized
  binary discriminant proof for even prime levels. No isometry search.
- [x] XCII — [Quadratic embeddings and trace metrics](quadratic-geometry.md) (§29.1–29.3, scoped reconstruction): exact weighted rank-two Gram, trace and metric duals, principal fractional ideals, and unweighted maximal-order canonical ranks. Integrated at f75e06acbc40 after [CI 47538252693](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47538252693); pinned Lean source inspected, printed PDF and rendered Markdown not independently verified.
- [x] XCIII — [Finite level structures and periodically labeled lattices](level-geometry.md) (§33.4, scoped reconstruction): arbitrary full-rank integer kernels within rank budget, exact quotient actions, supplied isometry checks, and coefficient-chart periodic motifs. Integrated at 2a4a06b7508b after [CI 47539771019](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47539771019); printed PDF and rendered Markdown not independently verified.
- [x] XCIV — [Exterior geometry, areas and volumes](exterior-geometry.md) (§10.5 and XXXIV): signed wedge coordinates, factored compound metrics, complementary dual volumes, typed exterior maps and supplied filtration volume ledgers. Integrated at 055a0ac913b5 after [CI 47553882357](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47553882357); printed PDF and rendered Markdown not independently verified.
- [x] XCV — [Reciprocal lattices and geometric density](reciprocal-geometry.md) (reuse duality and Gaussian mass): exact rational reciprocal periods, distinct motif density, rational phases and infinite Gaussian density enclosures, plus reciprocal rank-three filtration checks. Integrated at ba72bc06ee34 after [CI 47554420542](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47554420542); printed PDF and rendered Markdown not independently verified.
- [x] XCVI — [Dominance order and partition equations](partition-geometry.md) (§16.1–16.3, scoped reconstruction): exact ordered dominance, Abel curvature ledger, compressed partitions, reduced-width and paired-column losses, log-free determinant polygons and frozen diagram support. Integrated at b22b68db693a after [CI 47554854915](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47554854915); printed PDF and rendered Markdown not independently verified.
- [x] XCVII — [Exact geometric certificates](geometric-certificates.md) (§15.13–15.14 and Appendix C.4/C.6, scoped Euclidean reconstruction): exact rational form order and signed degree comparisons, supplied positive integral tensor-exterior witnesses and rigorous polygon slack bounds. Integrated at 52d23085759c after [CI 47556466386](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47556466386). Printed PDF and rendered Markdown not independently verified; no general solver or source Weyl certificate equivalence claimed.

For each item retain exact arithmetic, negative controls, independent
references, runnable documentation, source provenance and existing
CI requirements. No cryptographic or quantum routines.

## Unified symbolic geometry and certificate algebra — completed

Authorized continuation: combine verified classical geometry APIs while retaining independent checks of typed maps, metrics and certificate premises. This does not reopen the archived MDL or whole-paper translation.

- [x] XCVIII — [Certificate-preserving symbolic geometry](certified-symbolic-geometry.md): integral isometric transport of polygon and finite-level witnesses, typed e-graph extraction with independent replay. Integrated at e6b0079d398a after [CI 47556907156](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47556907156); rendered Markdown not independently verified.
- [x] XCIX — [Factored congruence witnesses and symbolic metrics](factored-congruence-witnesses.md): ambient or compound integral-form factors, global tensor bounds, lazy entries and small-factor transport, shared polygon ledger. Integrated at c10ddd77d436 after [CI 47557349496](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47557349496); rendered Markdown not independently verified. No arbitrary dense compression or runtime speedup claimed.
- [x] C — [Certified duality and subquotient operations](derived-geometric-certificates.md): replay dense or factored root witnesses and derive universal rank bounds under complementary duality, saturated flag interval quotients and integral isometries. Shared exact polygon ledger; no raw derived bounds accepted as root proof. Integrated at 422b9eee80f6 after [CI 47557934353](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47557934353); rendered Markdown not independently verified.
- [x] CI — [Certificate-preserving category-equation simplification](certified-graph-simplification.md): immutable typed edge frame, acyclic parallel-path ledger, ordinary contextual graph extraction and replay of explicit isometry or full-ambient adapted quotient polygon obligations. Integrated at aea39348f457 after [CI 47558377428](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47558377428). No general graph-to-map inference; rendered Markdown not independently verified.

These later chapter numbers are provisional, and each increment requires its own soundness argument and negative controls.

## Euclidean distance and minima — active

User-directed alignment with the paper: optimize Euclidean lengths and closest-point distances, not graph node count or accumulated route lengths. Classical bounded geometric examples only; no cryptographic or quantum routines.

- [x] CII — [Certified Euclidean minima and closest points](euclidean-minima-certificates.md): rank 1–4 exact rational box reference, independent successive length minima, closest-point tie counts and replay of rank-one polygon bounds for shortestness and uniqueness. Integrated at cfbf3356eb04 after [CI 47559469015](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47559469015); printed paper and rendered Markdown not independently verified.

- [x] CIII — [Successive-length bounds from certified filtrations](filtration-length-bounds.md): projected window-product inequalities from replayed rank bounds; exact comparison of individual length bounds, independent upper families and attained minima. Integrated at 3def5db4dec3 after [CI 47559845566](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47559845566); printed paper and rendered Markdown not independently verified.

- [x] CIV — [Symbolic synthesis of Euclidean length certificates](length-certificate-synthesis.md): bounded independent-vector proposals, verified integral-form candidates from ambient or compound Grams, rational polygon slack and symbolic incidence adapter. Integrated at 8e59c8e8ff25 after [CI 47560383692](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47560383692); printed paper and rendered Markdown not independently verified.

- [x] CV — [Arithmetic refinement of geometric length certificates](length-certificate-refinement.md): norm and exterior-volume grids, cross-window isolation and raw-proof portfolios, with optional supplied isometric charts. Integrated at 03af17a0000d after [CI 47565551931](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47565551931); rendered Markdown not independently verified.

- [x] CVIII — [Simple symbolic shortest-path search](symbolic-shortest-path.md): finite category graph, exact radical edge-length sums, checked routes and independent optimality verification. User-requested illustrated tutorial; distinct from SVP/CVP. Promoted to Chapter CVIII without renumbering existing chapters. Integrated at 02bd5cc99b1b after [CI 47567133230](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47567133230).

- [x] Illustrated supplement — [Simple symbolic shortest-vector search](symbolic-shortest-vector.md): signed unit connections as proposals, exact Gram lengths, global CIV/CV proof replay, distinct from routing. Integrated at 02bd5cc99b1b after [CI 47567133230](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47567133230).

- [x] CVI — [Comparative performance of symbolic geometric search](svp-benchmark.md): exact rank-two SVP benchmark with plain and matched pair-seeded enumeration, Gauss and symbolic proof, separated timing/memory/call counts and incomplete proposal control. Integrated at 66fd6762d7e3 after [CI 47568378288](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47568378288); full symbolic was slower than Gauss and pair-seeded enumeration on all exact cases.

- [x] CVII — [Lightweight first-minimum certificates](lightweight-svp.md): direct grid and one PSD check; matched five-way benchmark. Integrated at b380b6851c7d after [CI 47569564216](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47569564216); measured construction 13.7–17.2 times faster than full symbolic on the six exact Python 3.12 cases, not faster than Gauss or pair-seeded enumeration.

## Selective four-paper geometry salvage — TODO (2026-12-05)

[Today's checklist](four-paper-geometry-salvage-2026-12-05.md) lists pinned classical mathematical source locators and scope gates for Papers 1–4; no duplication of completed Paper 1 salvage or cryptographic algorithm reconstruction.

## Mathematical foundations and scope

The earlier [library application examples](../README.md#library-application-examples)
cover exact maps, parametric families, incidence deduction and category
algebra. The [ML-KEM paper examples](../README.md#ml-kem-paper-examples)
and [source proof index](source-proof-index.md) document canonical
slopes, degrees, duality, module lattices and tensor/Weyl constructions.
Reuse established results when relevant; this is classical mathematical
software, not a quantum sampler or a cryptographic attack.

Keep these interpretations distinct:

- Ordinary category terms encode exposed interfaces and directed
  connections; the upstream connection product is unchanged.
- The coordinate-span lattice, periodic translation lattice and
  regularized pair-feature incidence metric are different constructions.
- Graph equality is not typed-map equality, metric isometry, an
  order certificate, or a proof of canonical filtration.
- Lean proves the stated scoped lemmas, not the entire Python
  implementation or all Euclidean geometry.

## Verified baseline

Main commit
[`50f314f9a1565966867a0ffc60a23a74d47f15c1`](https://github.com/kummahiih/python-lattice-filtration-equations/commit/50f314f9a1565966867a0ffc60a23a74d47f15c1)
completed [main CI 47418498817](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47418498817).
The identical pre-integration head passed
[CI 47417986199](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47417986199):
435 unit tests, 1602 doctests over 105 documents, 84 executable
example modules on Python 3.10/3.12, dependency integrity, audits,
and Lean. The audits found no known vulnerabilities in covered
packages; the two non-PyPI project packages were not covered by
the advisory service. No new dependency was introduced in the
geometric and materials increments. Check the
[live main runs](https://github.com/kummahiih/python-lattice-filtration-equations/actions/workflows/tests.yml?query=branch%3Amain)
for subsequent results.

## Repository discipline

- Keep geometric extensions in the lattice package, with separate
  simplification rules; preserve upstream category algebra semantics.
  The reviewed upstream dependency pin is
  `77fe468c8b05159eb74de25540d649afc9f26395`.
- Use exact arithmetic and explicit domain/budget checks. Support
  arbitrary dimensions where mathematically justified, and report
  unsupported cases instead of approximating them as exact.
- Retain negative controls, independent reference comparisons,
  reproducible illustrations, executable documentation and historical
  chapter numbers. Add new examples to the relevant README topic.
- Follow the [security assessment](vulnerability-assessment.md) and
  [Lean proof scope](../lean/README.md). Never weaken assertions,
  skip audits, introduce admitted proofs or change dependency pins
  without review. Run all Python, documentation, example, dependency
  and Lean checks against the exact head.
- Work on a branch; verify current main before any non-force
  fast-forward. Preserve concurrent changes. Follow AGENTS.md unless
  the user explicitly directs a different integration workflow;
  the established user preference is no PR. No publication without
  explicit approval. Report unavailable rendering or other checks.

## Historical research

The [archived MDL experiments](../research/mdl/README.md) remain closed.
Do not resume those experiments or the archived paper translation work
without explicit user authorization. Preserve the frozen records,
reproduction commands, tests and proof coverage.

The [previous detailed continuation prompt](https://github.com/kummahiih/python-lattice-filtration-equations/blob/50f314f9a1565966867a0ffc60a23a74d47f15c1/doc/continuation-prompt.md)
retains historical implementation, CI and reconciliation checkpoints.
Those records are provenance, not active instructions.
