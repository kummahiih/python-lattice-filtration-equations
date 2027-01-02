# How much of the recent lattice mathematics is here?

[Research neighbors](../neighbors.md#ai-assisted-lattice-research-with-lean-proofs) · [Local Lean scope](../lean/README.md) · [Priorities](#what-to-process-next)

**24 December 2026** · Original comparison with [main at 806d91b](https://github.com/kummahiih/python-lattice-filtration-equations/tree/806d91ba8de88d8989e4840a393b67ddec1b95c8).

The source counts below retain that baseline. [CCXIV](tensor-grades.md),
[CCXV](full-sections.md), [CCXVI](glue-extension.md), [CCXVII](local-degrees.md),
[CCXVIII](planar-voronoi.md) and [CCXIX](planar-attachment.md) address the first six priorities below.

The strongest overlap is in **finite calculations with a supplied metric or flag**.
Four of the ten works below have a concrete result or example we can
check here. Six share tools or definitions. I found no local Lean proof
of a complete headline result from these ten works. For instance, counting
24 contacts in one packing says nothing about the density of every other packing.

The sample covers Euclidean lattices, their filtrations and closely related
arithmetic and periodic models. It includes a formal research release with
a separate exposition. I checked public sources with explicit AI involvement
and a named Lean result, using the revisions linked below. The dates in
[neighbors](../neighbors.md#ai-assisted-lattice-research-with-lean-proofs)
refer to the cited edition or proof revision. This is a selected reading list.
I inspected statements and proof sources without rebuilding the external projects.
A venue replay applies to its recorded targets. The Python checks below
exercise the existing code independently of Lean.

## Four direct comparisons

| Work and AI contribution | External Lean result | Local scope |
| --- | --- | --- |
| Gu · [GPT discovery and Claude formalization](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/paper/lattice-packing-d3-explicit.tex#L1219) | [`hsec_submodular`](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/lean/SpherePack/SecSubmod.lean#L17-L31) bounds the covolumes of full sections in sums of orthogonal spaces. | [Two primitive lines](../src/lattice_filtration_equations/slope_source_audit.py) in a plane. [`degree_parallelogram`](../lean/SlopeProof.lean) assumes additivity, projection and saturation bounds. Both results were external at the baseline. See the [later geometry proof](#real-section-update). |
| Li · [Gemini, Claude and GPT contributed ideas](https://hexagonmath.org/2612.02146v2) | [`optimal_density`, `attainment`, `periodic_uniqueness`](https://github.com/Felpix-Studios/sphere-packing/blob/7c17998e895690854512d486e44a824a00c4ee59/preprints/D4/lean/SpherePacking.lean#L16-L43) give the sharp four-dimensional bound, a witness and periodic rigidity. | [Exact shells](theta-cosets.md) for the witness. [`same_contacts`](../lean/LatticeFiltration/ContactGraphs.lean) preserves a contact relation under supplied bounds. It gives no global optimality or rigidity theorem. |
| Nilsson · [ChatGPT and Codex developed the argument and Lean proofs](https://certxiv.org/abs/certxiv:2612.00070v2) | [`degree_twelve_matrix_certificate` and `degree_twelve_explicit_counterexample`](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/89eecfe1581616e975f68ff172aeda472eaa7bec/ExplicitTarget.lean#L16-L43) separate the matrix identities from full log-unit transport and regulator equality. | The [typed map](../src/lattice_filtration_equations/transformations.py) checks the cleared matrix. There is no local construction of the fields or proof that the unit groups are exhausted. |
| Chen–Yuan · [Archon-Horizon with GPT-6 Astra, then author revisions](https://arxiv.org/pdf/2611.28474v1#page=8) | [`maximalSlope_orthogonalTensorPair` and `hermitianHNFiltration_orthogonalTensorPair`](https://github.com/YijunYuan/AdelicBostConjecture/blob/290aeed66c01138f66a39f50965bfb20d69da8b1/AdelicBostConjecture/Adelic/Induction/Bost.lean#L34-L104) concern Hermitian bundles over a countable characteristic-zero field with a proper, Archimedean-normalized adelic structure. Maximal slopes require nonzero factors. | [Positive integral diagonals](tensor-filters.md). [`product_cut`](../lean/LatticeFiltration/TensorFilters.lean) proves closure and [`tensor_iff`](../lean/LatticeFiltration/TensorAlternative.lean) characterizes rational feasibility by balanced comparisons. Neither supplies adelic semistability. |

### Full sections and index

For every set of pairwise orthogonal blocks, assume the lattice points
in their sum span that sum. Write $D(S)$ for the squared covolume of
those points, with $D(\varnothing)=1$. Exponentiating Gu's logarithmic
inequality gives

```math
D(S\cup T)D(S\cap T)\le D(S)D(T).
```

For two perpendicular primitive lines in the square lattice, the left
side is one. The [plane check](slope-source-audit.md) returns the index
of the generated sum and the ratio of the right side to the left.
The coordinate axes give equality. The diagonals miss the points with
coordinates of opposite parity, so the ratio equals the index squared.

```pycon
>>> from lattice_filtration_equations.slope_source_audit import parallelogram
>>> square = ((1, 0), (0, 1))
>>> for u, v in [((1, 0), (0, 1)), ((1, 1), (1, -1))]:
...     index, _, contraction, ratio, _, _ = parallelogram(square, u, v)
...     print(index, contraction, ratio)
1 1 1
2 1 4

```

Using just the generated sum in place of the full section would replace
the second left side by four and hide the strict inequality.
[Orthogonal decomposition](orthogonal-decomposition.md) rejects that
pair as a basis of the square lattice.

**CCXV update.** [The shared-axis example](full-sections.md#two-planes-sharing-an-axis)
keeps the ratio at four with a rank-one intersection. Gu's
[external index lemma](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/blob/fd20c5f3052ee6b67ca6705eae5bd2603ab1b82e/lattice-sphere-packing/lean/SpherePack/SecSubmodAux2.lean#L85-L138)
handles independent spanning lattice vectors. The new
[local coordinate proof](../lean/LatticeFiltration/FullSections.lean)
starts from two subgroups spanning the proposed join over the rationals
and derives the squared-index change. The
[Python calculation](../src/lattice_filtration_equations/full_sections.py)
also checks projection for overlapping and oblique sections. The real
submodularity theorem was external at this checkpoint.

### Real section update

The isolated geometry package now proves
[`Persistence.submodular`](../geometry/Persistence/Geometry.lean#L338)
for full sections of two real subspaces in a discrete module, including
skew spans. A primitive projected generator bounds each increment along
a saturated chain. This supplies the cost inequality used by
[arithmetic persistence](arithmetic-verification.md).
The asymptotic packing bound remains external.

### A packing witness in four dimensions

Take the signed Gram matrix from the [four-vector witness](record-grams.md#a-four-vector-witness).
Doubling the Gram entries scales distances by the square root of two.
The resulting minimum distance is two, so unit balls touch.

```pycon
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.theta_cosets import coset_shell_counts
>>> gram = ((2, 1, 1, 1), (1, 2, 0, 0), (1, 0, 2, 0), (1, 0, 0, 2))
>>> for k in (1, 2):
...     lattice = Lattice("D4", tuple(tuple(k*x for x in row) for row in gram))
...     shells = coset_shell_counts(lattice, (0,)*4, 2*k)
...     print(lattice.det_squared, shells == {0: 1, 2*k: 24})
4 True
64 True

```

Thus the scaled lattice has covolume eight. Dividing the four-ball volume
$\pi^2/2$ by eight gives $\pi^2/16$. This verifies the density calculation
for this example. The bound on other packings is Li's contribution.

The [CCXVIII shell check](planar-voronoi.md#9-a-separate-shell-check)
also maps all 24 coefficient vectors to the signed two-coordinate
roots. Its separate [planar calculation](planar-voronoi.md) evaluates
a true nonorthogonal cell. It covers neither Endres's high-dimensional
covering records and periodic quantizer comparison nor Graham's
local deformation criterion. See the [primary source notes](../neighbors.md#planar-voronoi-cells-and-projected-quotients).

### An isometry and its integral numerator

Use the three cyclic positions and two signs in
[Nilsson's formula](https://github.com/WillyNilsson/isometric-unit-lattices-lean/blob/89eecfe1581616e975f68ff172aeda472eaa7bec/Twin/RationalMatrix.lean).
Let $N$ be four times the matrix. The three entries in the tuple below
correspond to offsets zero, one and two. Orthogonality of $N/4$ says
$N^tN=16I$. This makes $N$ an integral isometric embedding from the
scaled Gram matrix into the unit one.

```pycon
>>> from itertools import product
>>> from lattice_filtration_equations.advanced_examples import matmul
>>> from lattice_filtration_equations.transformations import LatticeMap, identity_matrix
>>> labels = list(product(range(3), (1, -1), (1, -1)))
>>> def entry(x, y):
...     i, a, b = x
...     j, c, d = y
...     return (1 + a*c, b*d, a*b*c*d)[(j-i) % 3]
>>> N = tuple(tuple(entry(x, y) for y in labels) for x in labels)
>>> def scalar(k):
...     return tuple(tuple(k*x for x in row) for row in identity_matrix(12))
>>> inclusion = LatticeMap(Lattice("scaled", scalar(16)), Lattice("unit", scalar(1)), N)
>>> inclusion.is_isometric_embedding, inclusion.is_isometric_isomorphism
(True, False)
>>> matmul(matmul(N, N), N) == scalar(64), N != scalar(4), set(map(sum, N))
(True, True, {4})

```

The last line checks exact order three and the fixed all-ones vector
after division by four. The negative isomorphism test concerns the two
integer charts above. The paper's isometry acts on different lattices,
the logarithms of units in two nonisomorphic fields.

### One jump for a tie

Pair squared lengths from two diagonal metrics. Products are ordered
increasingly, which orders their negative half-logarithms decreasingly.
The entries below are cumulative ranks, including the zero stage.

```pycon
>>> from lattice_filtration_equations.tensor_filters import tensor_filter
>>> [tensor_filter((1, 4), (1, t)).metric.ranks for t in (2, 4, 8)]
[(0, 1, 2, 3, 4), (0, 1, 3, 4), (0, 1, 2, 3, 4)]

```

At four the middle products coincide. Their joint rank is two.
[CCX](tensor-filters.md#switch-the-middle-two-axes) keeps the labels
that distinguish the two strict orders even when the ranks agree.
The [general Gram product](tensor-geometry.md) exists separately.
The [canonical solver](../src/lattice_filtration_equations/filtration.py)
handles positive definite integral binary forms and positive integral
diagonals of arbitrary rank.

## Six works with related tools

| Work | What the external source proves | What is available here and where it stops |
| --- | --- | --- |
| [Endres, quantizers v1.3.0](https://github.com/inSeas0n/lattice-quantizer-records/blob/cbabae09c2312882bb87922d8059a2418b058e23/README.md) · Gemini assistance | [`d7Plus_lt_e7Dual_concrete`](https://github.com/inSeas0n/lattice-quantizer-records/blob/cbabae09c2312882bb87922d8059a2418b058e23/multishell_deeb/lean/LatticeQuantizer/D7PlusVsE7Dual.lean#L5418-L5452) compares the normalized second moment of a periodic nonlattice with that of the dual of E7. Other estimated records require their own evidence. | [Periodic motifs](crystal-operations.md) and [orthogonal moments](quantization.md) are separate. The library does not integrate a periodic Voronoi partition. |
| [Cooke v2](https://certxiv.org/abs/certxiv:2612.00117v2) · Muse, Claude and GPT | [`opening_ordinary_isometry_card_le_962010B`](https://github.com/kmcooke22/Paper-B-Lean/blob/3c7c62a1efe1ffa25c35f7789051a2364b3cbbd7/CLAIMS.md) bounds the count for the opening pair. The marked-prime separation result assumes an analytic rank hypothesis. | [Joint splitting](../src/lattice_filtration_equations/joint_projectors.py) measures an index and [`parity`](../lean/JointProjectors.lean) checks a two-coordinate obstruction. [CCXVI](glue-extension.md) proves the quotient criterion for supplied integral isomorphisms, with independent finite examples. None enumerates extensions to the two actual full unit lattices. The exact-count archives are separate from the original root. |
| [Tanaka](https://hexagonmath.org/2612.05232v1) · Codex, Gemini and Claude | [`unrestricted`](https://github.com/tomato414941/truth-mines/blob/e2f7f237d30e357facb1d7e07cbbb0070087f13e/TruthMines/SpherePackingArc/Unrestricted.lean#L9-L20) gives a strict asymptotic upper bound over arbitrary packings. | [Contact graphs](contact-graphs.md) and [packing radii](packing-covering.md) concern specified lattices. They do not bound an unrestricted supremum. |
| [Alpöge et al., Sernau rewrite](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) · Claude wrote the Lean text | [`shift_right`](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/FiltrationPairing.lean) calculates the effect of shifting jumps on a local height pairing. [`pair_sup_sub_pair_le`](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/QuotientVolume.lean) compares quotient changes under a monotonicity hypothesis. | [One-prime indices](one-prime-flags.md) and [relative heights](relative-lattice-height.md) are finite. In the external source a real filtration is a decreasing family in a valued order lattice. The Euclidean canonical flag alone supplies no such pairing. [CCXVII](local-degrees.md) proves finite signed length and weighted homothety laws, and tests the sum defect and projected covolumes. The real pairing and its comparison inequality remain external. |
| [Endres, coverings v1.0.0](https://github.com/inSeas0n/lattice-covering-records/blob/f7f318e1eb2aafb28394758cc2976139ec451aa8/README.md) · Gemini assistance | [`end_to_end_Theta_13` and `end_to_end_gamma_13`](https://github.com/inSeas0n/lattice-covering-records/blob/f7f318e1eb2aafb28394758cc2976139ec451aa8/lean/LatticeCoverings/OpenCoveringsRecords.lean#L56-L139) certify specific covering and packing-covering bounds. They provide examples, without optimizing over every lattice. | [CXXVI](packing-covering.md) takes a rational orthogonal chart. Its radius formulas cannot certify these nonorthogonal cells. |
| [Graham](https://hexagonmath.org/2612.00937v1) · OpenAI and Anthropic models | [`theoremB_spec` and `thmA`](https://github.com/6/clank-lab/blob/4cc20f6b812c3a610041fc13d5ffb25661a4fa5c/results/locally-optimal-lattice-quantizers/lean/README.md) give the criterion and second-order bound. The numerical moment bounds also rely on a written proposition and computer checks. | [`stage_moment_ledgers`](../lean/LatticeConcentration.lean) handles finite sums of weights. The missing steps include Voronoi facet integration and the deformation estimate. |

## Earlier sources

- **Anthropic.** Of 42 section rows in the [Paper 1 index](source-proof-index.md#whole-paper-coverage-map),
  28 say “Pending” and 14 record some treatment, sometimes just a convention.
  The latter count measures reading progress. [CIX](minima-filtration-examples.md)
  already contrasts the shared Papers 2–3 short-span definition with
  canonical slopes. For Paper 4 the [normalization example](normalized-covolume-translation.md)
  comes from Paper 1, so a separate correspondence remains open.
  This comparison covers classical geometry only.
- **Earlier GRH release.** [The December checklist](grh-geometry-salvage-2026-12-06.md)
  records rational product formulas, twists and index examples.
  The [index–covolume calculation](index-covolume.md#4-what-the-upstream-theorem-adds)
  omits the general auxiliary-column and conjugate-place hypotheses.
  The December 18 pairing above is a separate development.
- **OpenAI.** The [triangular energy theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Triangular/Energy/Universal.lean#L9-L23)
  and [single-lattice covering bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/LatticeCovering/Main.lean#L25-L34)
  go beyond our [finite shell counts](theta-cosets.md) and orthogonal radii.
  For the December tensor papers, [family 382](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md#L24)
  excludes the general tensor bounds and Hodge filtration comparison from
  its Comparator statements. [Family 385](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/385.md#L14)
  excludes the simultaneous comparison paper's main results. These
  papers therefore do not count as additional Lean targets here.

## The project's own papers

This comparison covers five specific editions and their pinned Lean
companions. See the [paper index](../paper/README.md) for current editions.
The last column compares **source files**. The middle columns describe
the mathematical overlap.

| Edition | Local Lean evidence | Boundary | Matching files |
| --- | --- | --- | ---: |
| [Arithmetic control v4](https://certxiv.org/abs/certxiv:2612.00067v4) | [`realization_minimum` and `ambient_optimum`](../lean/FlagRealizations.lean) handle minimization and counts for supplied stage data. | 19 of 41 [claim entries](../paper/arithmetic-control-v4/arithmetic-v4-claims.json) name a declaration. The [article interface](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean/AClaims.lean) is in the companion. The [general optimizer](general-flag-control.md) has its own geometric assumptions. | [25/31](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean) |
| [Dyadic roots v2](https://certxiv.org/abs/certxiv:2612.00136v2) | [35 named statements](../lean/LatticeFiltration/Claims.lean) include results about jump arithmetic. [`schur_identity`](../lean/LatticeFiltration/Sieve/RootTower.lean) handles the compression step. | The [proof map](https://github.com/kummahiih/lattice-root-probability-prime-sieve/blob/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f/CLAIM_MAP.md) distinguishes aliases from new results. Eight additional claims have written proofs, including the passage to the global flag. | [16/18](https://github.com/kummahiih/lattice-root-probability-prime-sieve/tree/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f/lean) |
| [Moving boundaries v3](https://certxiv.org/abs/certxiv:2612.00135v3) | [`walker_reconstruction`](../lean/LatticeFiltration/Sieve/MeanSquare.lean) recovers a bounded row length from bits. | The [analytic mean-square argument](https://github.com/kummahiih/Probability-root-prime-sieve/blob/54971a57f58fbe4b9c215ddd28e9f8385d13bf89/CLAIM_MAP.md) lies outside the finite identity. | [1/3](https://github.com/kummahiih/Probability-root-prime-sieve/tree/54971a57f58fbe4b9c215ddd28e9f8385d13bf89/lean) |
| [Quantum sieve v3](https://certxiv.org/abs/certxiv:2612.00131v3) | [`compulsory_phase_overlap`](../lean/LatticeFiltration/SupportScope.lean) treats the specified support and error family. | Read the [domain restrictions](https://github.com/kummahiih/quantum-sieve-verification/blob/1baefa89b7eceb79ac48fecfc4ed6476cc73d911/CLAIM_MAP.md) separately from the [support lattice filtration](quantum-supports.md). | [14/15](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911/lean) |
| [Ordered sieves v3](https://certxiv.org/abs/certxiv:2612.00128v3) | [`sieve_at_every_stage`](../lean/LatticeFiltration/Sieve/Stages.lean) treats finite pruning. | The [decoder](https://github.com/kummahiih/prime-sieve-functions/blob/99f171f802abaf054b9f870d349d0d259cf5821d/CLAIM_MAP.md) uses additional hypotheses and companion modules. The [v4 release](../paper/sieve-family-v4/README.md) is a different snapshot. | [12/22](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d/lean) |

To reproduce the last column, run `git ls-tree -r REV -- lean/` in each
checkout at the linked revision. Keep paths ending in `.lean`, including
import roots and audits. Count each companion file whose Git blob ID
occurs anywhere in this project's corresponding list. Renames count as
matches. The five rows give **68/89** file occurrences, or **67/88**
distinct blobs after deduplication. Different files can prove equivalent
statements and a shared import file can prove nothing. These counts do
not estimate a percentage of mathematics. A Python-only companion is
outside this comparison.

## What to process next

Ranked by relevance to canonical filtrations, reuse across papers and
whether a small independent example can detect a mistake. Each step
starts with a Lean statement of the invariant and its assumptions, then
checks the Python calculation independently.

1. **Merge equal tensor grades.** [CCXIV](tensor-grades.md) proves rank
   conservation for supplied weights and checks a nonorthogonal flag
   and a failed prediction. General adelic semistability stays external.
2. **Prove the full-section index correction.** [CCXV](full-sections.md)
   derives the determinant factor, checks both plane examples with and
   without a shared axis and separates the two sources of degree gain.
3. **Extend block isometries through glue.** [CCXVI](glue-extension.md)
   proves the quotient preimage and transport criteria and invariance
   under denominator multiplication. Computations distinguish equal
   indices, prime components, symmetry stabilizers and canonical ranks.
4. **Compare local degree changes.** [CCXVII](local-degrees.md) proves
   finite signed length and composition, reference independence, and
   weighted homothety laws, and compares actual grade determinants
   with primary-stage orders. Identical profiles can attach to different
   canonical flags. [Section 9](shifted-sections.md) adds a common-lift
   criterion in integer coordinates, finite differences and a sum of
   squares identity in Lean. The Smith interpretation and the sharp
   section bound for Euclidean stability are written arguments.
5. **Move from one shell to one nonorthogonal cell.** [CCXVIII](planar-voronoi.md)
   separates the scaled contact shell from planar covering. The
   [Lean proofs](../lean/README.md#ccxviii--planar-voronoi-cells) cover
   all integral bisector comparisons, finite area and moment sums and
   sorted conorm recovery. The real integration and splitting arguments
   remain written. Independent checks use all potentially cutting
   vectors in an explicit box and polynomial integration.
6. **Compare adjacent layers.** [CCXIX](planar-attachment.md) characterizes
   product equality for a canonical plane and a line. The
   [Lean proofs](../lean/README.md#ccxix--planar-attachments) bound the
   radius from semistability, compare all layers, integrate formal
   primitives, control overlap indices and evaluate triangular witnesses.
   The torus argument, sharp global criterion, real integrals and
   continuous extremal classification are written derivations.
   [Independent tetrahedra](../tests/test_attachment_reference.py) and a
   [polynomial check](../tests/test_attachment_extrema.py) test the formulas.
7. **Next — extremal attachments.** [The proposed geometry chapter](continuation-prompt.md#extremal-attachments)
   asks when the two triangular optima separate as the planar metric varies.
