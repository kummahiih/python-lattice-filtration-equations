# Continuation prompt: translate the Anthropic proof into category equations

Checkpoint: 2026-12-02. This is the active research plan for
python-lattice-filtration-equations. The user has explicitly redirected
**remaining research toward the filtration-related mathematical
proofs of Anthropic's paper and their MDL evaluation**. The scope change
below supersedes all earlier whole-paper completion instructions.

## Active scope redirection — 2026-12-03

Follow [user-directed issue #89](https://github.com/kummahiih/python-lattice-filtration-equations/issues/89).
MDL is the objective; translating the entire 283-page paper is no longer
a prerequisite. Preserve prior work and the full source inventory.

Define three nested subject-based corpora, before scoring:

- A: Section 10, canonical filtration, including required definitions
  and dependencies. Written coverage exists; audit proof completeness
  and equivalence before the preliminary MDL experiment.
- B: A plus the filtration-related structural mathematics of Section 11
  and necessary dependencies in Sections 9, 15 and the appendices.
- C: B plus structural tensor-product and Weyl filtrations, weighted
  flags, maximal slopes and their supporting proofs, emphasizing
  Sections 20, 21 and 25. Include needed Section 15 and intervening
  dependencies. Check actual statements, not just theorem-index labels.

At the next checkpoint, create a precise numbered-item manifest of A,
B and C with dependency links, inclusion rationale, status and explicit
exclusions. Freeze the subject-based selection before measuring
compression; do not make B/C membership depend on A's score. Treat
excluded necessary dependencies as declared common background or
unresolved obligations. Count any new prerequisites required by one
presentation. Do not label deferred material as translated.

Finish the current coherent Section 15 proof block, then audit and
simplify Corpus A before prioritizing the additional mathematics
of B and C. Do not mechanically translate intervening sections.
Use only mathematical exposition and fixed illustrative examples;
no operational cryptographic algorithms, quantum circuit construction
or attack implementations. Continue the existing test, Lean and
exact-head CI discipline.

Once A is audited, conduct the four-presentation comparison specified
below. Continue toward B and C regardless of A's outcome. Apply equal
simplification effort and fixed code-length accounting; report absolute
and marginal savings separately for A, B and C. Reject the compression
hypothesis when the declared criterion fails; do not extrapolate a
selected-corpus result to the whole paper.

## Current checkpoint: scoped pilots reproduced

The preregistered [A](../research/mdl/corpus-a/PILOT-RESULTS.md),
[B](../research/mdl/corpus-b/PILOT-RESULTS.md), and
[C](../research/mdl/corpus-c/PILOT-RESULTS.md) pilots were reproduced.
The category presentation did not beat cleaned conventional proofs;
the hybrid used the conventional records. The absolute category gap
grew at both extensions despite falling relative overhead. Preserve
the corpus boundaries, exact freezes, inputs, and results. Any
alternative encoding, hybrid policy or follow-on experiment is a new
comparison and must be specified before scoring, not retrofitted.
The remaining preprint work is synthesis, limitations, and independent
review if arranged; it does not resume a whole-paper translation.
Do not publish without separate approval.

## Post-hoc category substitution follow-up

The [v2 report](../research/mdl/category-v2/PILOT-RESULTS.md) compares the same corpora and encoder after removing duplicate graph narration. Keep v1 and v2 as separate experiments.

## Historical checkpoint: finish the block, then audit A

The Section 15 block closes with [LXIV](flag-lines-translation.md),
covering Definition 15.10 and Lemma 15.11. This is preserved for C.
Do not start another Section 15 translation before the Corpus A
audit. The [MDL corpus manifest](mdl-corpus-manifest.md) is the
selection and obligation register. Start on A01–A03, then the
threshold and characterization block A04–A08, and polygon recovery
A09–A11. Simplify the conventional and category presentations in
parallel at each stage. Freeze decoder, background and acceptance
criteria before scoring; start the preliminary A comparison after
its audit and simplification, without waiting for B or C's
translations. Earlier chapter checkpoints below are provenance,
not alternative active next tasks.

## Corpus A source-obligation audit checkpoint

The [A01–A03 audit](mdl-corpus-a-foundations-audit.md) checks
the degree and image obligations and records a reusable
[nonzero-map slope estimate](mdl-image-lemma-comparison.md).
The [A04–A08 audit](mdl-corpus-a-threshold-audit.md) compares typed
quotient vanishing and descent, and checks characterization and the
Euclidean/module bridge against the source. The [A09–A11 audit](mdl-corpus-a-polygon-audit.md)
adds the parallelogram and polygon-recovery obligations, completing
the first source-obligation pass. Next assemble and jointly check
the four complete proof streams and finalize their dependencies.
Use the [proof-record and review draft](mdl-proof-records-draft.md)
to prepare comparable inputs without exposing counts, and start with
A01–A03 and the [draft background register](mdl-corpus-a-common-background.md).
The [A01–A03 working packets](../research/mdl/corpus-a/foundations/README.md)
now give source, conventional, category and hybrid candidates for the
foundation block. The [A04–A08 working packets](../research/mdl/corpus-a/thresholds/README.md)
draft the threshold extension, and the [A09–A11 working packets](../research/mdl/corpus-a/polygons/README.md)
complete the draft inventory. The [first review pass](../research/mdl/corpus-a/REVIEW-PASS-01.md)
records mathematical corrections, and the [draft protocol](../research/mdl/corpus-a/PROTOCOL-DRAFT.md)
records candidate normalization and accounting. Review the exact
source transcription and all aligned obligations before freeze, applying
the project’s [`--paranoid` proof cross-check](../README.md#paranoid-proof-cross-check). The [final review candidate](../research/mdl/corpus-a/FINAL-REVIEW.md) and
[protocol](../research/mdl/corpus-a/FROZEN-PROTOCOL.md) specify the evidence
and encoding. Commit the exact preregistration and verify the snapshot
before running the pilot. The [Corpus A pilot](../research/mdl/corpus-a/PILOT-RESULTS.md) was
measured and reproduced after the release gate. Once its checked
results are merged, continue with the prespecified structural Corpus B
targets; preserve A's fixed input and negative comparison.
The [Corpus B draft obligation audit](mdl-corpus-b-audit.md) and
[Proposition 11.8 translation](module-intersection-determinant.md) set
out the structural extension. Next audit 11.1–11.6 dependencies and
assemble the four matched B packets before scoring B. The [Corpus B pilot](../research/mdl/corpus-b/PILOT-RESULTS.md)
was measured after a separate accepted freeze and reproduced. Proceed
with the prespecified structural Corpus C dependencies and proofs. Keep both cleaned lanes on the
same proof obligations, including common background charges.

## Corpus C structural translation checkpoint

The prespecified C route is in the [C source audit](mdl-corpus-c-audit.md).
The [15.12 weak-duality translation](weak-duality-translation.md)
concerns an already supplied comparison form and does not resume
the later application chapters. The [20.1–20.3 concordance](weyl-weights-translation.md) now
covers the weak Weyl vocabulary and metric transport. The [20.4–20.8 weak Weyl criterion](weak-weyl-criterion-translation.md)
separates the ordered integral agreement from orthogonal decomposition.
The [pseudo-basis and Pieri comparison](semistandard-pieri-translation.md)
now covers 20.9–20.13. The [assembly](weak-weyl-assembly-translation.md)
finishes 20.14–20.16. The [rectangular square and chart](tensor-square-chart-translation.md)
translate 21.1–21.4 with only the needed partition indexing from 16.3.
The [chart coefficient spaces and norms](tensor-square-norms-translation.md)
cover 21.5–21.7. The [joint orbit and filtered forms block](filtered-forms-translation.md)
covers 21.8–21.9 and the needed structural conditions of 19.4.
[Tensor-power composition and minimal isotypic selection](tensor-power-filtration-translation.md)
cover 25.5–25.6. [Weighted flags and their optimum](weighted-flags-translation.md) cover
25.7–25.11. The [paired invariant argument](isotypic-flag-translation.md) closes
25.12–25.14. The [maximal-slope comparison](maximal-slopes-translation.md) closes
25.15–25.16 and the structural parts of 25.1 and 25.4. Next
close the Corpus C dependency ledger and prepare equivalent four-lane
records; do not score before the review and freeze. Keep the frozen A and B experiments
unchanged and choose C dependency inclusions by the mathematical
needs of the selected statements, not measured lengths.

## Translation quality review — 2026-12-03

Before starting or merging the next increment, read the user's
[quality instructions in issue #62](https://github.com/kummahiih/python-lattice-filtration-equations/issues/62).
They refine the existing mission rather than redirect it.

- For each proof, state what mathematical deduction would be lost if
  the category equations were removed. Distinguish representation,
  certificate bookkeeping, active deduction and reusable theorems.
- At coherent proof-block boundaries, synthesize recurring patterns
  across proofs and compare competing derivations on identical premises.
- Compose existing Lean lemmas into larger meaningful deduction
  theorems when possible, without claiming full metric formalization.
- Fix the broken math source in XXXVI and XXXVII; inspect other
  translated formulas, add a lightweight control-character and targeted
  math-source regression check, and inspect rendering where possible.
  Use raw or correctly escaped strings for generated Markdown.
- Retain small worked examples, negative controls and honest
  comparisons. Keep a short accessible synthesis for the eventual
  preprint. Do not trade correctness or source coverage for novelty.

Continue the current proof block, then the selected filtration corpus. Do not
discard active work. Coordinate with open PRs and read live main before
editing; preserve exact-head CI and merge discipline.

## Final research objective: Minimum Description Length (MDL)

The user will use MDL to decide whether category-equation notation is
useful as a more economical mathematical language. The hypothesis is
that it reduces the total description length of the mathematical theory
without loss of deductive content. This is a falsification experiment,
not an attempt to prove the notation superior by construction.

### Research sequence

1. Complete the faithful selected-corpus translation and source proof index,
   including difficult cases and negative results. Do not select only
   proofs favorable to category equations.
2. Clean and simplify the complete translations. Consolidate common
   lemmas, eliminate redundant definitions, and search for cross-proof
   calculations. Allow conventional mathematics the same opportunity
   and comparable effort to simplify and reuse results.
3. Construct four complete, scope-matched presentations: the original
   Anthropic proof, a cleaned conventional proof, a cleaned
   category-equation proof, and a hybrid proof. Separate the mathematical
   proof corpus from pedagogical examples, commentary and optional tests;
   any certificates needed for deductive validity must still be counted.
4. Before final scoring, record a reproducible evaluation protocol:
   pinned source corpus, coverage map, equivalence of hypotheses and
   conclusions, common background theory, encoding, allowed macros and
   library costs, simplification budget and acceptance criterion.
   Exploratory measurements during translation are allowed but are not
   the final test.

### Description-length accounting

For any presentation P, use a common-background-relative two-part code:

    L(P | B) = L(language, definitions, extra rules and shared lemmas | B)
               + L(proofs and required certificates | B, those additions)

B is identical for all competitors and fixed before scoring. Do not
give category equations a free interpreter or a free pre-existing theorem
library while charging conventional notation for comparable machinery.
Count each reused definition or lemma once, plus its references; count
its proof and any non-shared prerequisites. Include encoding/decoder
overhead when not common. Do not double-count shared background, silently
move essential reasoning into an oracle, or count a graph equality as
a typed-map, metric or order proof. Fix common rules for name
normalization, alpha-renaming, imports, macros, and proof automation.
A supplied premise in one version must be supplied or proved on equal
terms in the other.

Use a deterministic reproducible code length in bits as the primary
MDL-inspired metric; specify the tokenizer/serialization, compressor or
prefix code, and dictionary/model costs before final evaluation. Report
normalized mathematical token counts, counts of independent definitions
and deduction rules, and formal proof sizes under comparable libraries
and automation as diagnostic measures, not interchangeable MDL scores.
Record absolute lengths, differences, relative savings, overhead and
amortization as the corpus grows. Check sensitivity to reasonable
alternative encodings and distinguish measured lengths from unknown
global minima or exact Kolmogorov complexity.

### Decision

Compare the cleaned category-equation version against the cleaned
conventional baseline, not just the unoptimized source. Require equal
deductive coverage and a strictly smaller total primary code length
to support the compression hypothesis in the declared experiment.
If this fails, reject that hypothesis for this corpus/protocol. Report
the hybrid separately; if only it wins, conclude selective usefulness.
If coverage or equivalence is incomplete, report the comparison as
inconclusive rather than claiming success or failure for the selected corpus.
Report uncertainty and sensitivity without changing the metric after
seeing the result. A negative outcome is scientifically valuable.
Compression does not settle distinct claims about discoverability,
verification, speed or ease of learning.

Do not interrupt the current proof translation to optimize the metric.
Preserve intermediate proof variants and provenance so the later fair
comparison is possible. The eventual Zenodo preprint should state the
hypothesis, complete translation and simplification procedure, encoding
and quantitative results, including negative findings. No publication
without user approval.

## Mission

Develop a continuous, source-grounded translation of the mathematical
proofs in *Galactic quasi-polynomial quantum algorithms for integral
and module lattices* into the original category-equation notation.
The target is the subject-defined filtration proof corpora A, B and C,
not unrelated parts of the paper or a few favorable examples. Work
incrementally, theorem by theorem and dependency by dependency. Concentrate on mathematical
understanding and proof explanation, not implementation of a
cryptographic attack or the paper's quantum algorithm.

The question is whether category equations can make difficult
mathematical arguments easier to discover, derive, communicate and
verify. A correct translation is useful even if no simplification
emerges; report that result honestly. Seek substantial symbolic
calculations, recurring deduction patterns, elimination of cases,
and connections between distant proofs. Do not select only examples
that make the notation look good.

Do not resume the old standalone research agenda (variable-target
equation compiler, square closure, other categorical completions,
general lattice discovery or performance optimization). Chapters
I–XXX and their tooling remain available as supporting infrastructure.
Extend or repair that infrastructure only when an actual proof
translation requires it, and explain which proof obligation motivates
the change. Keep earlier working results, tests and documentation.

## Starting point and verified checkpoint

- Repository: https://github.com/kummahiih/python-lattice-filtration-equations
- Original category algebra: https://github.com/kummahiih/python-category-equations
- Paper and formalization: https://github.com/anthropics/formal-math/tree/main/lattices
- [Chapter XXX: canonical-filtration proof translation](slope-proof-translation.md)
- Python: src/lattice_filtration_equations/slope_proof.py
- Lean: lean/SlopeProof.lean
- Tests: tests/test_slope_proof.py

PR [#51](https://github.com/kummahiih/python-lattice-filtration-equations/pull/51)
merged at a395de5aca9344675c88785265358e4660bd8eaf after exact head
2a144feba034a5a04ed1ecb573d1217d66fb56aa passed
[push CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46969273680)
and [PR CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46969284624).
Both Python versions passed 213 unit tests, 1027 doctests, examples
and audits; Lean passed. The post-merge
[workflow 46969761208](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46969761208)
reported success. Recheck live main and current workflows each session.

XXX reconstructs the canonical-filtration theorem using a score
H_t(A)=degree(A)-t*rank(A), supermodular degree, maximal-rank optimizers,
high/low order cuts, and the graph rectangle residual. Exact finite
powerset examples check 72 admissible two-axis degree tables; an
independent model checked 612 threshold cases. A graph residual
recovers an upper cone, not necessarily the numerical low family.
Optional factors compress a transitive inclusion chain syntactically,
not its materialized edge count. These are useful distinctions, not
evidence of a speedup or a better proof of all lattice geometry.

The existing Lean results are conditional integer/order/graph
lemmas, not the full original real/module-lattice theorem. The
source mapping to Lemma 10.6, Theorem 10.7, Corollary 10.8,
Lemma 10.10 and Theorem 10.1 follows the earlier reading; the PDF
could not be retrieved again during XXX. The mapping and hypotheses
need a fresh audit against the actual paper and original Lean proofs.

## XXXI checkpoint (historical for the next step)

- [Source audit and Lemma 10.10 translation](slope-source-audit.md).
- [Proof index, pinned PDF and upstream Lean references](source-proof-index.md).
- XXX was audited against the November 2026 PDF and relevant original
  Lean bodies. In the paper 10.7 greatestness, nesting and both chain
  bounds use vanishing, not the Chapter XXX score-supermodular arguments.
  10.10 has been translated separately, with an exact rank-two check of
  the quotient diamond, projection, finite index and line saturation.
- Baseline main was 4e1a221e3be031577e77702f2e2152e80b277942 with
  [successful push CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46972310666).
  Recheck the live branch and the exact XXXI head and workflow records
  before relying on its verification state. The original algebra
  dependency was not advanced.

The next task from this checkpoint was to translate the Additivity, Index and Images clauses of Lemma 10.5
as one metric dependency block. Start from the pseudo-basis and exterior
power proof and the upstream Lean bodies. Reuse typed quotient matrices
and exact Gram calculations; exhibit a projection/additivity example,
a nonsaturated image, and a negative control. Keep the remaining
clauses and all other paper sections indexed; distinguish source proof,
alternatives, runnable slices and conditional local Lean results.

## XXXII checkpoint (historical for the next step)

- Merged [PR #54](https://github.com/kummahiih/python-lattice-filtration-equations/pull/54) at d7a42c4e51568353b703674f376472c2816cbced after [exact-head push CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46978567700) and [PR CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46978588643) passed.

- Chapter XXXI merged in [PR #53](https://github.com/kummahiih/python-lattice-filtration-equations/pull/53) at 86278f41ff3c50cc447111313173a69b941efc20 with [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46974457668) successful.
- [XXXII](degree-laws-translation.md) translates Lemma 10.5 Additivity,
  Index and Images with an exact quotient-metric and nonsaturated-image
  example. The example separates volume from the operator bound: the
  determinant test can pass even for a map that expands one direction.
  Local Lean proves conditional integer ledgers. Recheck live main and
  the exact XXXII head and workflow records for verification.
- The next task from this checkpoint was Lemma 10.5 Duality, including the annihilator's quotient/subobject
  isometries, the reversal and negation of the extrema, and the precise
  connection to Corollary 10.8(c). Read the PDF and original Lean proofs.
  Use a nonorthogonal rational Gram, show the quotient dual metric and
  not just an abstract dual graph, and include a negative control for a
  false identification of algebraic transpose with the metric adjoint.
  Then prioritize the remaining non-algorithmic degree and polygon
  dependencies from the source index.

## XXXIII checkpoint (historical for the next step)

- [XXXIII](slope-duality-translation.md) translates Lemma 10.5
  Duality and its use in 10.8(c). The frozen triangle reverses,
  but exact typed maps and metric quotient identities are separate.
  In the worked skew example, using a principal block instead of the
  dual quotient Schur complement gives the wrong norm, and algebraic
  transpose is not the primal metric adjoint.
- The next task from this checkpoint was Tensor products and Scaling in Lemma 10.5.
  Read the source and upstream determinant proofs. Give exact
  Kronecker, exterior-power and place-scaling checks, distinguishing
  abstract map equalities from real metric/degree formulas. Keep
  Finiteness separate and follow its actual cited/upstream proof.
- Recheck exact XXXIII head and workflow records, and keep the original
  algebra dependency pin unchanged.

## XXXIV checkpoint (historical for the next step)

- [XXXIII](slope-duality-translation.md) merged in [PR #55](https://github.com/kummahiih/python-lattice-filtration-equations/pull/55) at cd8e34829248a00c450bcaa47140a257cfb92840; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46979508047) passed.
- [XXXIV](degree-products-translation.md) translates Tensor products
  and Scaling in Lemma 10.5. The frozen membership graph computes the
  shared exterior multiplicity; Gram determinant and place weights
  are checked independently. Local Lean is conditional integer
  arithmetic. Recheck exact XXXIV workflow records.
- The next task from this checkpoint was Lemma 10.5 Finiteness. Read the upstream proof
  finite_le_deg and the Euclidean exterior/discreteness dependency.
  Translate the reduction, including why the Euclidean realization
  is injective on saturated submodules, the normalization factor in
  the covolume bound, and why fixed-rank maximal degrees exist.
  Distinguish the paper's cited Grayson proof from the proof actually
  read. Supply a small exact height example and a missing-saturation
  or wrong-height control. Once done, prioritize Lemma 10.11 and
  the neighboring non-algorithmic polygon criteria, or revisit
  faithful Theorem 10.7 details as the source index indicates.

## XXXV checkpoint (historical for the next step)

- [XXXIV](degree-products-translation.md) merged in [PR #56](https://github.com/kummahiih/python-lattice-filtration-equations/pull/56) at 61ac528f89dfe51b21e7a64ca7aedcebb561e328; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46990606952) passed.
- [XXXV](slope-finiteness-translation.md) closes the Finiteness
  translation for Lemma 10.5. Grayson's cited proof uses exterior
  powers and finite fibers, whereas upstream Lean bounds a common
  reduced-basis ball. Preserve that distinction. The exact rank-four
  example separates 36 short sign-normalized exterior vectors from
  30 planes and checks primitive, decomposable and skew-coordinate
  controls. Local Lean is only a bounded-code slice.
- The next task from this checkpoint was Lemma 10.11. Verify Definition 10.9 and the needed polygon
  characterization from Corollary 10.8, then translate the strict
  local concavity/degree certificate in full. Supply a worked exact
  rank-profile example, a control illustrating why the strict
  inequality and the concave majorant conditions cannot be dropped,
  and a comparison with upstream Lean's criterion. Recheck exact
  XXXV workflow records and keep the algebra dependency unchanged.

## XXXVI checkpoint (historical for the next step)

- [XXXV](slope-finiteness-translation.md) merged in [PR #57](https://github.com/kummahiih/python-lattice-filtration-equations/pull/57) at df7366d2c63e53ec0152bdb572e65f23658fd05c; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47008179746) passed.
- [XXXVI](slope-polygon-criterion-translation.md) translates Lemma 10.11.
  The frozen rank stencil routes cap neighbors, while the written proof
  excludes a distinct equal-rank candidate using the saturated diamond.
  The equal-block example shows why true rank bounds are not enough
  without concavity. Local Lean is only the conditional integer ledger.
- The next task from this checkpoint was Definition 10.12 and Lemma 10.13. Read the upstream finite
  polygon and stage recovery proofs; show why a strict vertex of the
  candidate envelope must be attained, then use 10.11 with the true
  polygon as upper bound. Test a missing stage at the equality boundary
  and make the distinction between approximating the polygon and
  identifying actual submodules. Keep the algebra dependency unchanged.

## XXXVII checkpoint (historical for the next step)

- [XXXVI](slope-polygon-criterion-translation.md) merged in [PR #58](https://github.com/kummahiih/python-lattice-filtration-equations/pull/58) at da99d810cc4ccec18369252a1240914a266970b4 after both exact-head workflows passed; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47017020421) passed.
- [XXXVII](slope-candidate-polygon-translation.md) translates Definition
  10.12 and Lemma 10.13. It derives attainment by lowering an
  unattained strict corner, preserves candidate identity in a frozen
  witness graph, and gives a missing stage at gap exactly twice the
  approximation error.
- The next task from this checkpoint was a faithful standalone translation of Lemma 10.6 (slope
  vanishing), read the exact statement and upstream body again.
  Trace the implications through the quotient by the kernel, image
  and saturation; distinguish metric inequalities from typed maps
  and prove the strict and equality cases carefully. Reuse 10.5
  and the source audit, and prepare the faithful follow-up for 10.7.
  Do not treat the alternate supermodular score proof as the source
  proof. Keep the algebra dependency unchanged.

## XXXVIII checkpoint (historical for the next step)

- [XXXVII](slope-candidate-polygon-translation.md) merged in [PR #59](https://github.com/kummahiih/python-lattice-filtration-equations/pull/59) at 7eba58ca42b6fd3bc7f6a769e99896a091c52f36; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47017978227) passed.
- [XXXVIII](slope-vanishing-translation.md) translates Lemma 10.6 and
  separates the nonzero image argument from the zero case and the
  strict cutoff from its equality boundary. A principal Gram block
  incorrectly suggests vanishing of a nonzero map; the Schur
  complement gives the true norm. Local Lean is arithmetic only.
- The next task from this checkpoint was to translate Theorem 10.7(a,b) following the paper and compare
  the relevant original Lean proof bodies (including generic degree
  lemmas, not only wrappers). Show why the score maximizer exists,
  why it is saturated, how maximal rank forces strictness in the
  quotient, and how 10.6 forces the two containment statements and
  uniqueness. Retain the score-supermodular proof as an alternative
  rather than silently substituting it. Use a small exact case
  where a lower-rank score maximizer does not satisfy the strict
  quotient cutoff, and make the typed zero map distinct from the
  order consequence. Keep 10.7(c,d) as the natural next block
  unless they can be given faithful treatment separately.

## XXXIX checkpoint (historical for the next step)

- [XXXVIII](slope-vanishing-translation.md) merged in [PR #60](https://github.com/kummahiih/python-lattice-filtration-equations/pull/60) at 8f3ae539fdc9c00eb5bc6f204d583f84bf58668c; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47024555361) passed.
- [XXXIX](slope-threshold-projection-translation.md) translates Theorem
  10.7(a,b), separating score existence and the maximal-rank tie
  rule from genuine projection vanishing. A lower-rank tie gives
  a nonzero projection with the same graph as the zero control.
- The next task was Theorem 10.7(c,d). Trace the restricted map to a shifted
  target quotient and justify its norm bound. Then translate both
  two-step chain inequalities via the paper's vanishing maps,
  including the descent to the quotient and its surjectivity.
  Compare the upstream generic and Hermitian proofs. Keep
  reconstruction XXX's alternative separate. Use exact examples
  with a strict boundary and typed zero composition. Afterward
  revisit Corollary 10.8 and Definition 10.9 faithfully.

## XL checkpoint (historical for the next step)

- [XXXIX](slope-threshold-projection-translation.md) merged in [PR #61](https://github.com/kummahiih/python-lattice-filtration-equations/pull/61) at a9fa620fc2c87bdc992155d7485be7ed19565481; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47039419510) passed.
- [XL](slope-shift-chain-translation.md) translates Theorem 10.7(c,d).
  It compares graph edge inference with direct typed descent and
  gives a cross-proof synthesis of projection arguments. The formula
  repairs in XXXVI–XXXVII are guarded by source-level tests, not
  a complete rendering validator.
- The next task was Corollary 10.8 and Definition 10.9. Compare the threshold
  chain, semistable quotient characterization and unique polygon
  vertices with the actual PDF and upstream Lean. Reuse earlier
  quotient and duality lemmas; do not redo them as label identities.
  Separate faithful and alternative derivations, and show why the
  interval endpoint convention matters in an exact example. Audit
  Theorem 10.1 afterward.

## XLI checkpoint (historical for the next step)

- [XL](slope-shift-chain-translation.md) merged in [PR #64](https://github.com/kummahiih/python-lattice-filtration-equations/pull/64) at a63d3e57e8448cfcdcf8950ecdf61cd24a50d5d9; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47050392850) passed.
- [XLI](slope-canonical-polygon-translation.md) translates Corollary
  10.8 and Definition 10.9. Only the upper boundary is determined
  by finitely many rank maxima, not the whole plot. A tied support
  face keeps the right endpoint, and the complementary dual cut
  swaps closed and strict thresholds. The example compares the
  residual with direct Boolean order on the same input.
- The next task was a faithful standalone translation of Theorem 10.1 and its
  connection to Definition 9.3. Audit the original proof and Lean
  bodies; inventory the notation and hypotheses from 10.2–10.4,
  distinguish Euclidean and module rank and the isometry/invariance
  step, and reuse the slope and dual arguments rather than
  presenting repeated results as new. Do not claim Section 10
  finished before its remaining definition/example coverage is
  checked.

## XLII checkpoint (historical for the next step)

- [XLI](slope-canonical-polygon-translation.md) merged in [PR #66](https://github.com/kummahiih/python-lattice-filtration-equations/pull/66) at 57f06d2d75555a2d31e243661ca2111fc333b6af; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47069718046) passed.
- [XLII](slope-module-bridge-translation.md) translates Theorem 10.1,
  relates it to Definition 9.3, and reproduces Example 10.2. The
  Gaussian tied-cut example distinguishes an arbitrary minimizer
  from the greatest one; the action residual derives closure only
  in coordinate spans. The merged MDL protocol remains unchanged;
  the ordinary, graph and hybrid distinctions are provenance only.
- The next task was a source-grounded concordance for Definitions 10.3–10.4.
  Pin down module rank, Archimedean place weighting, determinant
  ideals, saturated quotients and dual metrics, the two extrema
  and semistability, and compare the number-field and Euclidean
  conventions precisely. Reuse 10.5–10.9 rather than repeating
  their proofs; record remaining scope and then choose the next
  foundational proof dependency in the live whole-paper roadmap.

## XLIII checkpoint (historical for the next step)

- [XLII](slope-module-bridge-translation.md) merged in [PR #67](https://github.com/kummahiih/python-lattice-filtration-equations/pull/67) at 0e090089aafe951076d9374bcec8919735451731; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47072852739) passed.
- [XLIII](hermitian-definition-concordance.md) maps Definitions
  10.3–10.4 and completes the written Section 10 block in the
  source index. The mixed-place example distinguishes the two
  Archimedean weights and the quotient Schur complement. The
  common covolume offset does not turn a Euclidean sublattice
  search into a submodule search. No MDL scoring yet.
- The next task was Definition 11.1 and Corollary 11.2, the non-algorithmic
  Euclidean threshold and its immediate consequences. Use
  the established 10.5–10.7 slope facts, track the equality
  endpoint and dual/quotient directions, and avoid re-proving
  existing lemmas or implementing a decoding or attack workflow.
  Continue on remaining in-scope proof blocks in the live index.

## XLIV checkpoint (historical for the next step)

- [XLIII](hermitian-definition-concordance.md) merged in [PR #68](https://github.com/kummahiih/python-lattice-filtration-equations/pull/68) at d899f2d498e9d3ebac06b0a84037084928b906cb; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47076568078) passed.
- [XLIV](euclidean-threshold-translation.md) translates Definition
  11.1 and Corollary 11.2, including both endpoint conventions,
  the dual and quotient comparisons, and the proof via the zero
  score. Exact controls separate short vectors, cut membership
  and normalized determinant without semistability.
- The next task was a source-grounded concordance for the mathematical
  quantities in Definition 11.3 and the non-operational comparisons
  in Corollary 11.4, as appropriate. Separate inequalities from
  definitions and keep any required external dependencies explicit.
  Keep the graph role honest, and do not implement decoding or
  other attack workflows. Record scope boundaries in the index
  without blocking safe foundational work.

## XLV checkpoint (historical for the next step)

- [XLIV](euclidean-threshold-translation.md) merged in [PR #69](https://github.com/kummahiih/python-lattice-filtration-equations/pull/69) at f622aeb7a02fe120452427f1a9b8ff114df6cb32; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47082689196) passed.
- [XLV](successive-determinants-translation.md) covers Definition 11.3
  and Corollary 11.4. The finite multiplicative support retains unit
  factors for the rightmost rank; the analytic steps use Poisson
  summation and Minkowski separately. A skew flag shows that
  sorting Gram–Schmidt lengths does not give the canonical slots.
- The next task was Lemmas 11.5–11.6, the mathematical module-rank and
  rank-one corollaries and the exact rational comparison of
  determinants. Reuse 10.1 and 11.2–11.4; distinguish index,
  Hadamard, and the signs of the rational comparison. Do not
  present a procedure for abusive use or decoding. Afterward
  record scope boundaries for operational sections and keep
  advancing the remaining mathematical dependencies.

## XLVI checkpoint and next increment (XLVII)

- [XLV](successive-determinants-translation.md) merged in [PR #70](https://github.com/kummahiih/python-lattice-filtration-equations/pull/70) at 5f261734552c8e6368fab50392c30ae7f8d929c1; [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47090089449) passed.
- [XLVI](module-lines-determinant-translation.md) translates
  Lemmas 11.5–11.6, separating the equality of generator support
  from finite index and strict Hadamard. It records both directions
  of the positive-power comparison without constructing a decoding
  procedure.
- Next: discharge the general mathematical dependency for 11.4
  by reading Appendix A.2 and translating the basic Gaussian mass
  identity and the applicable monotonicity proof. Keep analytic
  dependencies explicit; numerical checks on fixed toy lattices
  are not sampling or decoding. For sections whose operational
  details are out of scope, record the boundary and continue with
  the safe mathematical dependencies instead.

## XLVII checkpoint and next increment (XLVIII)

- [XLVI](module-lines-determinant-translation.md) merged in [PR #71](https://github.com/kummahiih/python-lattice-filtration-equations/pull/71); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47095306263) passed.
- [XLVII](gaussian-mass-translation.md) translates the Poisson identity,
  coset bounds and reciprocal-width monotonicity in A.2(a,c). It links
  the general mathematical justification used in Corollary 11.4 and
  checks exact rank-one shell counts and width comparisons.
- Next: read A.2(b), Remark A.3 and Lemma A.4 with the upstream Lean
  proof bodies; translate the generic quadratic estimate and linear
  moment bound. Keep analytic estimates and finite exact examples
  separate. Do not construct sampling or decoding procedures.

## XLVIII checkpoint and next increment (XLIX)

- [XLVII](gaussian-mass-translation.md) merged in [PR #72](https://github.com/kummahiih/python-lattice-filtration-equations/pull/72); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47099917855) passed.
- [XLVIII](gaussian-tilt-translation.md) covers A.2(b), A.3 and A.4.
  The examples pinpoint the failure at the critical quadratic tilt
  and at the wrong sign of the linear shift.
- Next: translate A.5 and A.6(a), the general mass bound outside a
  ball and the basis-dependent upper bound on dual mass, reusing
  A.2 and the rank-one shell envelope. Audit A.6(b) and A.7 as a
  separate proper-subspace block. Stop at mathematical estimates;
  do not implement operational use.

## XLIX checkpoint and next increment (L)

- [XLVIII](gaussian-tilt-translation.md) merged in [PR #73](https://github.com/kummahiih/python-lattice-filtration-equations/pull/73); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47104571938) passed.
- [XLIX](gaussian-envelopes-translation.md) covers A.5 and A.6(a)
  with (A.1), distinguishing the weighting metric from the ball
  metric and a shifted conditional sum from a centered product.
- Next: translate A.6(b) and A.7 on proper-subspace mass, using
  the two metric deformations and A.5 where appropriate. Then
  reassess the next pure-mathematical dependency in the source
  index. Do not construct sampling or decoding procedures.

## L checkpoint and next increment (LI)

- [XLIX](gaussian-envelopes-translation.md) merged in [PR #74](https://github.com/kummahiih/python-lattice-filtration-equations/pull/74); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47109282156) passed.
- [L](gaussian-subspace-translation.md) covers A.6(b) and A.7 and
  completes written coverage of the Gaussian-mass lemma block of
  Appendix A.2. The two normal stretches agree on the subspace,
  but their dual normal scales and determinant costs differ.
- Next: write the structural concordance for Definition 9.3
  (pp. 42–43), closing the dependency of the §10–11 chapters.
  Reuse XLII–XLIV and XLVI rather than repeating their proofs.
  Distinguish the integral rank, saturation, quotient geometry,
  the action of the inverse on dual coordinates, and restriction
  of scalars along the squared action. Keep algorithmic parts
  separate and out of scope.

## LI checkpoint and next increment (LII)

- [L](gaussian-subspace-translation.md) merged in [PR #75](https://github.com/kummahiih/python-lattice-filtration-equations/pull/75); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47114829299) passed.
- [LI](module-definition-concordance.md) covers Definition 9.3
  and its structural remarks with a signed action, an invariant
  coordinate change after squaring, and a typed metric quotient.
- Next: concordance for the pure geometric definitions and
  normalizations in Definition 1.2 and Convention 9.4. Connect
  integral inner products, dual Gram matrices and relative
  trace/norm to the Appendix A.2 chapters. Audit remaining
  neighboring statements separately; do not turn definitions
  into sampling, decoding, or other operational procedures.

## LII checkpoint and next increment (LIII)

- [LI](module-definition-concordance.md) merged in [PR #76](https://github.com/kummahiih/python-lattice-filtration-equations/pull/76); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47119757385) passed.
- [LII](lattice-conventions-concordance.md) covers Definition 1.2
  and Convention 9.4, separating exact basis geometry, the
  algebraic dual, and the relative trace/norm.
- Next: concord Definition 1.3 with the form and scalar-width
  Gaussian mass of Appendix A.2, including the inverse
  covariance convention and a fixed exact normalization
  example. Keep the distribution definition separate from
  generating samples and from the neighboring operational
  statements; do not implement those statements.

## LIII checkpoint and next increment (LIV)

- [LII](lattice-conventions-concordance.md) merged in [PR #77](https://github.com/kummahiih/python-lattice-filtration-equations/pull/77); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47125337604) passed.
- [LIII](gaussian-definition-concordance.md) covers Definition 1.3
  and the Appendix A.2 normalization. The exponent in dual
  coordinate space is the inverse of the shape form, not the
  covariance operator, and the shifted law has its own mass.
- Next: translate Proposition 2.1, the congruence lemma for
  lattice isometries, and Definition 2.2, the order on orthogonal
  projections mapping the dual to the lattice. Test why the
  modulus-two variant fails and why orthogonality alone does
  not guarantee the projection membership condition. Keep any
  neighboring operational constructions separate.

## LIV checkpoint and next increment (LV)

- [LIII](gaussian-definition-concordance.md) merged in [PR #78](https://github.com/kummahiih/python-lattice-filtration-equations/pull/78); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47131395096) passed.
- [LIV](isometry-congruence-translation.md) translates Proposition
  2.1 and clarifies Definition 2.2. The strict norm argument
  needs more than modulus two; identical coordinate support can
  pass or fail dual integrality depending on the Gram matrix.
- Next: translate the structural algebra of Proposition 2.3
  (pp. 22–23), connecting the involution proof, commuting
  projections, and the Boolean algebra to unimodular orthogonal
  summands. In particular, distinguish its greatest projection
  from the ambient identity. Do not develop or implement
  operational uses of this structure.

## LV checkpoint and next increment (LVI)

- [LIV](isometry-congruence-translation.md) merged in [PR #79](https://github.com/kummahiih/python-lattice-filtration-equations/pull/79); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47137018936) passed.
- [LV](boolean-projection-translation.md) translates Proposition
  2.3(a–d). The commuting projections give a Boolean algebra
  whose top can be strictly smaller than the ambient identity.
  Its atoms give the indecomposable unimodular summands.
- Next: translate the pure form and degree comparisons in
  Lemma C.4(a,c), pp. 257–258: trace-form definiteness across
  places and exact rational tests after exponentiating degree
  inequalities. Separate C.4(b)'s quantitative eigenvalue bound,
  which depends on C.1(b) and the metric normalization of 15.2(a).
  The remaining operational uses of the Section 2 group are not
  part of this next increment.

## LVI checkpoint and next increment (LVII)

- [LV](boolean-projection-translation.md) merged in [PR #80](https://github.com/kummahiih/python-lattice-filtration-equations/pull/80); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47143079403) passed.
- [LVI](trace-degree-translation.md) translates Lemma C.4(a,c).
  It separates the trace of the bilinear form from the
  entrywise coefficient trace, and checks strict versus weak
  degree tests as exact rational comparisons.
- Next: translate the spectral bound of C.1(b) and C.4(b),
  pp. 256 and 258, with the normalized trace basis identity
  from Lemma 15.2(a). Exhibit a failure of transporting the
  rational bound unchanged to a real place, and explain the
  halving and power-of-two rounding. Keep the treatment to
  the structural estimate rather than its operational uses.

## LVII checkpoint and next increment (LVIII)

- [LVI](trace-degree-translation.md) merged in [PR #81](https://github.com/kummahiih/python-lattice-filtration-equations/pull/81); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47149822925) passed.
- [LVII](spectral-transport-translation.md) translates C.1(b),
  15.2(a) and C.4(b): rational eigenvalue lower bounds, the
  normalized trace basis, and the factor of two in transporting
  a bound to a real place.
- Next: translate C.1(a,c) as structural statements about
  the size of a supplied Hermite basis and the Gram forms of
  a sublattice, quotient, and dual. Reuse the spectral lower
  bound from LVII. Keep integer completion and metric volume
  distinct from support manipulation.

## LVIII checkpoint and next increment (LIX)

- [LVII](spectral-transport-translation.md) merged in [PR #82](https://github.com/kummahiih/python-lattice-filtration-equations/pull/82); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47155333409) passed.
- [LVIII](hermite-size-translation.md) translates C.1(a,c).
  It uses the spectral lower bound for basis size and
  gives an exact quotient Gram example alongside a torsion
  control. All parts of C.1 now have written coverage.
- Next: translate the remaining structural assertions of
  Lemma 15.2(b,c), p. 97, on the trace-dual basis and the
  placewise geometric bound for the specified cyclotomic
  coordinates. Do not treat the latter as a recovery or
  closest-vector procedure.

## LIX checkpoint and next increment (LX)

- [LVIII](hermite-size-translation.md) merged in [PR #83](https://github.com/kummahiih/python-lattice-filtration-equations/pull/83); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47159580762) passed.
- [LIX](trace-dual-coordinates-translation.md) translates
  15.2(b,c), completing written coverage of 15.2. The trace
  dual is not generally closed under products, and the
  coordinate error bound is not a placewise minimization.
- Next: translate 15.3 (p. 97), from the Chebyshev recurrence
  to the norm-two element and its prime quotient. Restrict
  the claim to the ideal named in the proposition, not an
  additional uniqueness or ramification theorem.

## LX checkpoint and next increment (LXI)

- [LIX](trace-dual-coordinates-translation.md) merged in [PR #84](https://github.com/kummahiih/python-lattice-filtration-equations/pull/84); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47160782417) passed.
- [LX](prime-two-translation.md) translates 15.3: the Chebyshev
  polynomial vanishes at the real field generator, the
  norm is two, and the specified ideal has quotient
  the two-element field.
- Next: concord Definition 15.4 and translate Lemma 15.5(a,b),
  pp. 97–98, separating normalized Euclidean metric,
  Euclidean covolume and Arakelov degree. Include the
  rank-one comparison and a normalization control.

## LXI checkpoint and next increment (LXII)

- [LX](prime-two-translation.md) merged in [PR #85](https://github.com/kummahiih/python-lattice-filtration-equations/pull/85); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47166862417) passed.
- [LXI](normalized-covolume-translation.md) covers 15.4 and
  15.5(a,b): the normalized trace volume factor, the saturated
  line inequality, and why deleting a zero contribution does
  not change the ambient mean's denominator.
- Next: concord Definition 15.6 and translate the structural
  parts of Lemma 15.7 around the real-subfield action, preserved
  Euclidean metric, rank, and canonical filtration. Keep any
  representational complexity claims distinct from the proof
  of the preserved geometry. Do not implement downstream
  operational uses.

## LXII checkpoint and next increment (LXIII)

- [LXI](normalized-covolume-translation.md) merged in [PR #86](https://github.com/kummahiih/python-lattice-filtration-equations/pull/86); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47172627597) passed.
- [LXII](real-subfield-translation.md) covers Definition 15.6
  and Lemma 15.7's structural claims: the Euclidean metric,
  underlying group, and canonical filtration survive the
  real-subfield presentation. The computational encoding
  assertion is distinguished, not translated.
- Next: concord Definition 15.8 and translate the geometric
  inequalities in Lemma 15.9(a,b), pp. 98–99, on relative
  operator norms, degree bounds and products of positive
  integral forms. Keep this to the structural mathematics
  and fixed examples.

## LXIII checkpoint and next increment (LXIV)

- [LXII](real-subfield-translation.md) merged in [PR #87](https://github.com/kummahiih/python-lattice-filtration-equations/pull/87); [post-merge CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47174518905) passed.
- [LXIII](integral-form-bounds-translation.md) covers 15.8 and
  15.9(a,b), using the image, index and duality bounds to control
  slope. The category residual finds distinct pairs for an
  exterior product; typed weights evaluate the retained pair.
- Next: concord Definition 15.10 and translate the structural
  statements of Lemma 15.11(a,b), pp. 99–100, on Weyl modules
  and flag lines. Distinguish shared-basis flag products from
  arbitrary products, and rank-one degree from support.

## Method for each proof

Present the original mathematical statement and hypotheses in your
own words with precise source references. Then give the category
equations and a complete readable derivation, followed by a
step-by-step correspondence to the source proof. Label alternative
arguments separately from faithful translations. Preserve the exact
meaning of the paper's mathematical objects.

Use the real C, I, O, +, *, - operators wherever meaningful. A category
equation should do calculational work where possible. Do not rename
arbitrary mathematical assertions as C labels and claim that the
graph notation proves them. Identify which obligations are graph
equivalence, typed-map equality, metric/isometry, order/score
arithmetic, or an external theorem. Retain all exposed interfaces
and connector/literal dispatch for contextual equality. Distinguish
ordinary C(), literal O, typed zero maps and the adjoined formal zero.
No unrestricted associativity or unproved algebraic law.

For each proof block, include a small understandable worked example
before general formalism, exact arithmetic or symbolic checks where
appropriate, a negative control where the proposed deduction fails,
and a comparison against the ordinary mathematical proof. Explain
what is actually easier, what has not changed, and what becomes
harder. Record missing prerequisites; never disguise them as solved.
Explore competing equivalent formulations and choose on clarity and
mathematical substance, not merely expression length.

Keep human-readable Markdown with runnable doctests, example modules,
regression tests, and Lean statements with proofs and explicit
hypotheses. Extend the existing Lean model where it can genuinely
establish a step; document the boundary to the source's full metric
formalization. No sorry/admitted proofs. Do not import extra axioms
or change toolchain/dependency/security pins merely to make a proof
pass. Reuse typed maps, exact Gram/quotient checks, category residuals
and prior infrastructure only as needed for the translation.

## Repository and verification discipline

Maintain the continuous numbered README research collection (I–XXX
and subsequent translation increments), plus the dedicated source
proof index. Each increment should have a concrete readable chapter,
runnable examples, tests and an accurate Lean scope entry. Preserve
prior material and keep the original algebra dependency pinned to
77fe468c8b05159eb74de25540d649afc9f26395 unless a separately justified
and reviewed change is necessary. Work on a branch; verify exact-head
Python 3.10, Python 3.12, doctests, examples, dependency audits and
Lean. Merge only after all required exact-head checks pass. Record
actual CI links, counts, failures and limitations; check post-merge CI.
Update this active prompt and source roadmap after every increment.

The intended eventual Zenodo preprint should be a simple, concrete
account of what the complete translation reveals, supported by
executable examples and exact proofs. Do not publish without user
approval and authorship/licensing review. Avoid unsupported novelty,
efficiency, cryptographic or pedagogical claims. The translation
itself and its mathematical lessons are the research deliverable.

## Historical checkpoint (reference only)

The complete earlier continuation history, including the deferred
standalone research agenda and verification records for I–XXX, is
preserved in Git at
[the pre-redirection prompt](https://github.com/kummahiih/python-lattice-filtration-equations/blob/a395de5aca9344675c88785265358e4660bd8eaf/doc/continuation-prompt.md).
It is historical reference, **not an active task list**. If it
conflicts with this prompt, this prompt takes precedence.
