# Filtration MDL corpora: selection and audit register

Source: the immutable Paper 1 PDF and upstream Lean revisions listed
in the [source proof index](source-proof-index.md). The source index
preserves the full inventory; this register defines what we intend to
measure. The inclusion criterion is mathematical relevance and proof
dependency, not existing translation quality, apparent compressibility,
or formal library availability. No scores have been computed.

## Corpus A: canonical filtration

**Selected theorem and definition inventory:** all of printed Section
10, pp. 53–60, including the module assertion in 10.1 and its proof
near the end of 10.3. Freeze the following scope now. Audit its
dependency closure, obligations and presentation boundaries before
freezing the scoring input. Any dependency correction must be logged
with its source and mathematical reason before scoring.

| Audit unit | Obligations to retain | Existing material |
| --- | --- | --- |
| A01 · 10.3, 10.4 | Number-field places and weights; saturation and quotients; induced, tensor, exterior and dual metrics; degree, slope, extrema and semistability; pseudo-basis identity (10.2), including normalization | [XLIII](hermitian-definition-concordance.md) |
| A02 · 10.5, all seven clauses | Additivity, Index, Images, Duality, Tensor products (including exterior powers), Scaling, Finiteness and attained fixed-rank maxima; include the paragraph deriving the extrema and equivalent semistability criterion | [XXXII](degree-laws-translation.md), [XXXIII](slope-duality-translation.md), [XXXIV](degree-products-translation.md), [XXXV](slope-finiteness-translation.md) |
| A03 · 10.6 | Strict slope gap forces the map to vanish; keep the nonzero image assumption and operator norm hypothesis | [XXXVIII](slope-vanishing-translation.md) |
| A04 · 10.7(a,b) | Existence and uniqueness of the threshold term; open lower and closed upper threshold endpoints; all maximizers lie in the greatest one, including ties | [XXXIX](slope-threshold-projection-translation.md) |
| A05 · 10.7(c,d) | Norm-shift functoriality, isometric special cases and both chain bounds, with the original hypotheses | [XL](slope-shift-chain-translation.md) |
| A06 · 10.8(a–c), Characterization | Strict slope descent, semistable quotient metrics and (10.3); endpoint conventions, reversed annihilator filtration, interval subquotients, uniqueness and vertex uniqueness | [XLI](slope-canonical-polygon-translation.md) |
| A07 · 10.9 | Filtration, polygon and successive slopes; endpoint and supporting-line conventions | [XLI](slope-canonical-polygon-translation.md) |
| A08 · 10.1 and bridge to module lattices | Euclidean existence and uniqueness; semistability and strict normalized-determinant rise; functorial/isometric invariance, saturated module terms and module quotient rank | [XLII](slope-module-bridge-translation.md) |
| A09 · 10.10(a,b) | Parallelogram inequality with saturation, and the rank-one degree bound with the stated normalization | [XXXI](slope-source-audit.md) |
| A10 · 10.11 | Strict proper-term criterion with supporting bound, equality point and strict neighboring gaps | [XXXVI](slope-polygon-criterion-translation.md) |
| A11 · 10.12, 10.13 | Candidate polygon definition and term recovery with source rank/degree hypotheses; retain strict versus weak boundary behavior | [XXXVII](slope-candidate-polygon-translation.md) |

Keep Example 10.2 and Fig. 10.1 as an exact validation fixture;
exclude their pedagogical exposition from *all four* primary streams
unless the audit identifies a required deductive witness. Preserve
printed unnumbered bridges, statements and equations necessary for
the listed proofs, even if not given an index label.

### A dependency and equivalence audit

- Include Definition 1.2 vocabulary and the Euclidean lattice and dual
  conventions from Appendix A.2 (printed p. 247), orthogonal quotient
  and integral saturation, and the portions of Definition 9.3 needed
  for module ring, rank, isometric action, saturated submodules and
  Euclidean restriction of scalars. No Gaussian sampling, level-two
  isometry group or operational work is required by A.
- The [draft common-background register](mdl-corpus-a-common-background.md)
  names the admitted background, including the normalization bridge for
  Grayson’s Lemma 1.15. Before freeze it must name standard linear algebra,
  logarithm and convexity facts, finite-rank projective modules over
  Dedekind rings, basic ideal norm/trace/discriminant identities and
  the chosen boundary of standard lattice facts. A specific imported
  theorem must be listed with its applicable hypotheses. In particular,
  the source cites Grayson for 10.5 Finiteness: include the precise
  cited statement and its dependency cost under a common policy, or
  include the proof if introduced on only one side. Do not silently
  treat the target theorem as free in just the original presentation.
- The printed argument and the upstream Lean reorganization are
  different references. For example, record that the local Finiteness
  treatment is a reconstruction where appropriate, and check whether
  the threshold development invokes the parallelogram rule before the
  printed order does. Alternate proof order is allowed only after
  auditing for circular imports and preserving the same obligations.
- Next audit deliverable: a row for each clause, with pinned source
  span; typed hypotheses and conclusions; source arguments,
  shared prerequisites, exact examples and controls; and which local
  Lean slice actually checks the claim. Label any unmet obligation
  and repair it before scoring. Start with A01–A03, then A04–A08,
  then the parallelogram and polygon recovery block A09–A11. Mark
  reuses across the blocks on both the conventional and category sides.
  Current written coverage is not yet a four-way equivalence audit.

The [A01–A03 foundations audit](mdl-corpus-a-foundations-audit.md)
and [paired image-lemma rewrite](mdl-image-lemma-comparison.md)
record the first reviewed block. The [A04–A08 thresholds audit](mdl-corpus-a-threshold-audit.md)
checks the next block and compares conventional and graph-assisted
descent. The [A09–A11 polygon audit](mdl-corpus-a-polygon-audit.md)
completes the first source-obligation pass. The reversible byte framing is
a candidate only; the [proof-record and review draft](mdl-proof-records-draft.md)
proposes a token policy without freezing or scoring it.
The [A01–A03 working packets](../research/mdl/corpus-a/foundations/README.md)
assemble the first block across all four presentations; their checks are
structural only. The [threshold working packets](../research/mdl/corpus-a/thresholds/README.md)
extend those drafts through A08, and the [A09–A11 packets](../research/mdl/corpus-a/polygons/README.md)
close the draft inventory. The [revised results](../research/mdl/category-v2/PILOT-RESULTS.md)
report all three corpora. Preserve the frozen scope and proof obligations
as B extends A.

## Corpus B: structural threshold and determinant theory

B contains all of A. Prespecified additional targets are 11.1–11.6
(pp. 60–63): Euclidean threshold sublattices, the full structural
bounds and shift/isometry clauses, successive determinants, smoothing
as an analytic parameter, rank-one submodule comparisons and the
exact supplied-data determinant threshold comparison of 11.6. Retain
mathematical proof obligations, including strict/weak endpoint
behavior; do not build a solver. Include the standalone intersection
determinant inequality of 11.8 for an abstract exact sequence of
module lattices, not its attack application. The use of A02 here
is an explicit shared deduction. The [Corpus B obligation audit](mdl-corpus-b-audit.md)
records all selected clauses without inspecting B lengths, and the
[11.8 structural proof](module-intersection-determinant.md) gives the
initial new block.

Audit 9.3, 9.4 (only needed notation) and Appendix A.2(a) Poisson
summation, its exact consequences actually used in 11.4, and the
cited Minkowski theorem as prerequisites. Include additional Appendix
A estimates only if a selected structural conclusion needs them;
preserve other existing material without scoring it. The Section 11
decoder-specific constants and claims from 11.7 and 11.12 onward,
Theorem B, and the target-vector embedding and recovery results
11.9–11.11 are outside B. Existing coverage of 11.1–11.6 is linked
in the proof index; closure and clause-level audit remain open.

## Corpus C: tensor, Weyl and weighted-flag theory

C contains all of B. Prespecified structural targets and scope gates:

| Source block | Targets and limits |
| --- | --- |
| §15 supporting theory | 15.4–15.12 as needed for normalized volume, restriction of scalars, positive integral forms, tensor/exterior metrics, Weyl modules and weak duality. Mathematical assertions only; no encoding or solver runtime, construction or use of operational certificates. 15.1–15.3 enter only where dependencies genuinely need the field/trace facts. |
| §20 weak Weyl filtrations | 20.1–20.16, including named Facts 20.2 and 20.8 as declared imports or expanded proofs under the same policy. Retain hypotheses and metric maps rather than replacing them with graph labels. |
| §21 tensor-square and filtered spaces | 21.1–21.9, including 21.5 and 21.8, for structural tensor-square filtrations, affine-chart identities and norm/rank comparisons. Include mathematical clauses of 21.10–21.14 only if needed by the selected maximal-slope proof, with individual, source-checked justification before freezing C. Exclude algorithm stages and uses. |
| §25 weighted flags and maximal slopes | 25.1(a), structural portions of 25.1(b) needed for comparison, 25.4, 25.5–25.16 (including the imported Minkowski and Hilbert–Mumford facts as applicable). Retain 25.3 as a validation case under the same rule as Example 10.2. Exclude 25.17 certificate applications from this primary corpus and any algorithm for finding forms or flags for an operational workflow. |

Dependencies are not automatic whole-section inclusions. Resolve the
actual uses (for example 16.3's shape notation in §21 and cited
representation-theory and transference results in §§20/25), identify
precise severable assertions, and log any unresolved premise rather
than hiding it in common background. B/C candidate membership is
recorded before A scoring; neither membership nor prioritization is
allowed to depend on A's result. Freeze each expanded manifest and
its dependency rows before evaluating that corpus. No assertion here
claims existing translation completeness for B or C.

The [Corpus C source routing audit](mdl-corpus-c-audit.md) records
the mathematical dependencies. The [15.12 structural translation](weak-duality-translation.md)
closes the first supporting weak-duality block; begin 20.1–20.8
next. No measured A or B input has changed, and C is not frozen.

## Measurement preregistration gate

After auditing and simplifying A, and before viewing any score,
commit the precise A manifest, common-background register, source
extraction, notation/normalization and decoder, and all four
equivalence records. A well-defined A pilot can run without completing
the expanded *translations*. Do not use partial A proof samples as a
claim about A. Compare original Anthropic, cleaned conventional,
cleaned category-equation, and hybrid. Preserve original proof
structure in the original lane; apply the same transcription
normalization to all lanes, not a simplification to the original.
Give both cleaned lanes the same review passes and log shared
deductions, proof rewrites and any asymmetry.

Proposed primary encoding to review before freeze: canonical typed
token stream, UTF-8 token dictionary in first-occurrence order,
unsigned LEB128 lengths and token IDs, with a byte-level framing for
ordered sections. Charge dictionary bytes and references, including
the declaration, inference rule, hypothesis, conclusion and any
needed certificate blocks. Define the tokenizer and decoder, names
and citation/reference policy in code plus round-trip fixtures before
scoring. Use one common codec for all lanes and charge any
lane-specific expansion rules, proof automation or interpreter.
Tokens and comparable Lean sizes are diagnostic, not substitutes for
total bits; incomplete Lean coverage must remain explicit. Compare
full corpus totals and overhead, and marginal growth from A to B to
C under the frozen metrics, with sensitivity reported separately.
A tie or loss against cleaned conventional does not support the
compression hypothesis, even if the category lane beats the original.
A hybrid win is reported as selective usefulness, not a category-only
win. Unverified deductive equivalence means the result is inconclusive.

Do not publish without approval. The eventual preprint reports the
encoding, scope and exclusions, all four results and the conclusions,
including negative results.
