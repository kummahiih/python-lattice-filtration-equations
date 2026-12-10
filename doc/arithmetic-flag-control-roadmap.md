# Research track — Arithmetic control of canonical filtrations

Working title: **Arithmetic Control of Canonical Filtrations in Lattice
Agreement Domains**. Independent research; no institutional affiliation
is implied. This is a research notebook, not a submission-ready manuscript
or a priority assertion.

## Candidate mathematical core

- [CXLVI](arithmetic-flag-control.md): exact minimum index over all
  planar finite-index sublattices realizing a prescribed rational
  canonical line, construction by one congruence, and exact count
  by divisors of the index. Proof in the chapter, implementation
  and independent HNF-enumeration tests accepted in PR #244.
  Section 3 now derives the all-index limiting unstable fraction 3/pi,
  a uniform normalized shortest-length threshold law for 0 < t <= 1,
  and an elementary divisor-dependent error estimate. These agree with
  classical modular-surface geometry; no priority claim.
- [CXLVII](complete-flag-control.md): accepted global minimum index for a prescribed complete saturated flag in arbitrary finite rank, exact count of minimizers and fixed-index HNF count. Greedy diagonal is componentwise minimal among all feasible Hermite diagonals; a congruence realization extends to the original agreement chart. This is stronger than diagonal-only optimization. The proof uses the classical slope criterion, not a general flag discovery algorithm.
- [CXLVIII](partial-flag-control.md): accepted exact global minimum for a rank-three (1,2) partial canonical flag, reduced to the first positive planar semistable count above the strict volume bound. Every minimizer retains the ambient primitive first line. Fixed-index counts include the exact upper-row HNF multiplicity. Example: projected Gram diag(1,4) and first squared length 4 give volume lower bound 3, true minimum 4, unique non-diagonal HNF minimizer; congruences realize the same index inside a certified agreement domain.
- [CXLIX](block-flag-control.md): accepted common block-HNF theorem. A feasible sequence of block indices is governed by semistability within each projected block and strict normalized covolume order. The greedy sequence is componentwise least, hence globally optimal, and the number of minimizers includes the exact cross-block residue multiplicities. Existence for widths one/two follows from CXLVI; the subsequent [CL research note](stable-sublattice-existence.md) supplies a mathematical proof of arbitrary-rank existence, removing the abstract theorem's condition. Dualization preserves index but exchanges sublattice and superlattice optimization. Mixed rank-four (1,2,1) example has minimum index 12 and four minimizers; (2,2) example has minimum index 8 and eight minimizers. Accepted in PR #247.
- CXLII–CXLV: complete homogeneous agreement kernels, intrinsic
  versus inherited flags, saturated minima stages and finite
  congruence intersections. These give the typed transformation
  application and independent arithmetic certificate.
- The minimum is over sublattices of a fixed lattice with its fixed
  metric, not over isometry classes or arbitrary changes of metric.
  The line's primitive generator can change after restriction.

## Literature audit (targeted comparison, not exhaustive)

The [paper literature audit](../paper/arithmetic-flag-control-literature.md) now records exact theorem comparisons, primary-source page references, remaining access limitations, and an intrinsic subgroup-extension proof of the counting factor. Grayson Corollary 1.30 is the direct canonicality reference; Casselman's quotient decomposition is relevant structural precedent. Forst–Fukshansky address a related extension problem with a different objective. Hecke equidistribution supplies related existence results; the Goldstein–Mayer full text was unavailable, so the precise fixed-index implication remains conditional on checking the full theorem. The proposed contribution is the specific inverse optimization and counting formulation, not the classical ingredients.

The source and novelty obligations are separate from mathematical
correctness. The initial search inspected abstracts, bibliographic
metadata and available excerpts, not a complete reading of each paper.

- Stuhler and Grayson, canonical slope filtration and semistability.
  [Grayson, Reduction theory using semistability](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf)
  is already in the research neighbors. Compare the positive log
  covolume convention and strict extremal-point criterion.
- Coulangeon and Nebe, [Slopes of Euclidean lattices, tensor product
  and group actions](https://arxiv.org/abs/1806.04984), classical slope
  conventions and characterization of the canonical filtration.
  Theorem 1.5 was located in available text; audit the full source
  before final citation. Coulangeon, [On slopes of isodual lattices](https://doi.org/10.5802/pmb.48),
  provides additional context on the prior theory.
- Baake, Scharlau and Zeiner, [Well-rounded sublattices of planar
  lattices](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/166/4/83737/well-rounded-sublattices-of-planar-lattices).
  The abstract establishes overlapping planar sublattice enumeration,
  but well-roundedness is not the same as semistability. Verify the
  full bibliographic record and detailed counting results.
- [Tempered perfect lattices in the binary case](https://www.sciencedirect.com/science/article/abs/pii/S0022314X24000672):
  directly neighboring prime-index sublattices and short-vector
  geometry. Audit definitions and classification before any novelty
  claim about prime neighbors.
- [Translates of rational points along expanding closed horocycles
  on the modular surface](https://doi.org/10.1007/s00208-021-02267-7):
  Hecke operators, cusp geometry and distribution of points.
  Investigate whether the exact finite counts already follow from
  classical Hecke/cusp-height identities. Do not equate related
  distribution theorems with novelty.

The minimum-index theorem and directional count are elementary
consequences of planar area geometry and HNF. Treat them as baseline
lemmas unless a wider literature audit establishes a stronger
contribution. The novel-looking application is deliberate arithmetic
selection of canonical agreement domains with checked typed maps;
its mathematical value must also be assessed independently.

- [CL research note](stable-sublattice-existence.md): constructive existence of strictly stable finite-index sublattices in arbitrary rank, explicit rounding bound, and sufficient exact rational Gram certificate using the A_n minor bound. The abstract block optimum and counts are now unconditional. [CL certificate chapter](stability-certificates.md) proposes a sufficient root-form certificate, exact rational LDL witness construction and a complete budgeted semistability decision using primitive exterior coordinates and saturated wedge kernels. A rank-four example exhibits only middle-rank instability.

## Next mathematical increments

1. The planar divisor-sum asymptotic is now derived in CXLVI, Section 3.
   Extend the finite counting API to general exact normalized thresholds
   in (0,1] and test against independent complete HNF enumeration.
   Compare the direct error estimate with known Hecke/cusp results;
   audit the full source statements before making any novelty claim.
2. CXLVII solves the complete saturated flag case over all sublattices, not only diagonal scalings. CXLVIII reduces the rank-three (1,2) partial flag to planar semistable counts and proves the global minimum formula; the search is bounded but any returned optimum is global. CXLIX proposes the common greedy block-index theorem for widths one/two and proves the precise dual superlattice correspondence. The CL note derives the existence and index bound. CL provides both certificates and the complete bounded decision. [CLI](general-flag-control.md) integrates the general block optimizer while keeping the optimized rank-one/two paths. The targeted prior-work comparison and [working manuscript](../paper/arithmetic-flag-control-draft.md) are recorded; the independent standalone verifier is implemented; the standalone verifier passed CI and the [proof and reference audit](../paper/arithmetic-flag-control-proof-audit.md) is drafted; next prepare the typeset candidate and immutable reproducibility artifacts; see the [manuscript plan](../paper/arithmetic-flag-control-outline.md). A failed sufficient certificate or exhausted budget must never be treated as instability. Keep quotient semistability distinct from volume thresholds.
3. Study simultaneous requirements on multiple prescribed directions
   or stages and on several typed guarded transformations. Separate
   incompatible canonical targets, arithmetic index constraints,
   image saturation indices and operator norm requirements.
4. Compare with known results on Hecke neighbors, lattice cusp
   heights and semistability. Identify a question not already
   resolved by elementary normal-form arguments. Expand only if
   there is a clear mathematical contribution.
5. Produce a standalone verifier, examples and manuscript after
   the proof and novelty gates. Maintain immutable version links,
   exact source and artifact provenance, and distinguish finite
   verification from general proof. Acknowledge AI assistance.


## Repository status

PR #244 initially completed Lean successfully and failed one Markdown
math compatibility test among 778 Python 3.12 tests; the parallel Python
3.10 job was cancelled. The mathematical formula is unchanged by the
syntax fix. The papers index now links this unpublished track. The corrected exact-head CI run 48235853999 passed Python 3.10, Python 3.12 and Lean; PR #244 merged at `ac72f8572cce6e0aebb985dfd37b4bb2793d5b71`. CXLVII passed exact-head CI run 48254630600 and merged in PR #245 at `66c251c685d55d15a20b8bf44f8924f2f2cb0ad9`. CXLVIII passed exact-head CI run 48302684233 and merged in PR #246 at `c79e51c0475ec0db5928b19a1f75fdabf12de258`. CXLIX initially passed Lean but failed one Python negative test because the substituted HNF was identical to the valid witness. The fixture now substitutes a different shear and retains the rejection assertion. Corrected exact-head CI run 48311944595 passed all three jobs and PR #247 merged at `a2b386d1ec610c7be079918a436737c628490bb5`. CL passed exact-head CI run 48344618014 and merged in PR #248 at `47cacd1a425795570b54894f40cee11e3188a25c`. CLI passed exact-head CI run 48371241862 and merged in PR #249 at `16983acbfbc89c3258d483b1f8c1a55a165c54db`. The targeted literature audit and intrinsic counting proof passed exact-head CI run 48379246949 and merged in PR #252 at `261c81b83afbe8386b71897632bc3dc0b0470db4`. The self-contained manuscript draft additionally derives an ambient counting corollary from the subgroup-lift torsor. Local independent enumeration confirms four kernel minima and sixteen ambient minima among 155 and 651 index-four HNFs, respectively. The manuscript PR #254 passed exact-head CI run 48383286801 and merged at `147e5a41af524932cfc9ef64bb9b8cf723ad5aef`. The standalone verifier checks finite counts without importing the library; local independent calculations also confirm eight kernel and eighty ambient realizations at index eight, grouped into the predicted individual lift families. Its exact source passed local Python 3.13.5 replay (see [verification record and hashes](../paper/arithmetic-flag-control-verification.md)); exact-head CI run 48664795741 passed all three jobs; PR #258 merged at `26c741f51cb68f7a8c47b8dbef584e930edfe3e3`. These are paper documentation and verification increments, not another numbered chapter. Missing Lean formalization is a separate workstream; do not edit Lean sources for this paper increment. No paper has been
submitted. The asymptotic derivation is not a Lean theorem, and the
current API tests only the instability threshold t=1.

## Publication gates

Require exact statements and proofs, independent exhaustive finite
controls, accepted Python/Lean CI, explicit boundaries and
counterexamples, accurate source attribution, and a defensible
contribution relative to prior work. No paper version, DOI or
external submission is created by opening this track.
