# Resume the theta correspondence programme

Begin in kummahiih/python-lattice-filtration-equations. On “please continue”, fetch main, inspect open PRs, their exact head checks and unresolved reviews in this repository and kummahiih/python-category-equations. Read AGENTS.md, this checkpoint, the [roadmap](theta-research-roadmap.md), [pinned source index](theta-source-index.md), [worked example](theta-cosets.md) and historical [lattice research state](continuation-prompt.md). Preserve unrelated work and archived papers. Advance a mathematical increment, test, document, commit, open a PR and merge after required checks pass. Record source assumptions and counterexamples. Keep candidate publication work separate and obtain explicit instruction before submission.

## Checkpoint on 13 December 2026

Initial audit and first Phase II implementation, chapter CLIII, on branch research/theta-coset-shells from 9a9a824c488e6d9ed3975a2874fd480756f57873. Both repositories started with successful main/default-branch runs and no open PRs. [PR #269, commits, merge and live checks](https://github.com/kummahiih/python-lattice-filtration-equations/pull/269). Use the PR and git history for integration status after this entry was written.

* Exact rational shifted shells use the existing complete dual-Gram box (positive ranks 1–4), sparse coefficients and a candidate budget. The executable example decomposes the integer line by parity. A skew-basis test uses an independent rectangular reference in an isometric chart.
* The full local Python 3.12 suite passed 824 tests against the pinned category dependency. Documentation doctests and the pinned Lean 4.34 build were run. ThetaCosets.parity_shell and parity_chart_unique cover only the line decomposition. The proof of box completeness is mathematical documentation. Hosted tests also cover Python 3.10, dependencies, examples and Lean.
* Classical results reconstructed here include the equalizer universal property, saturation and the finite-index obstruction, orthogonal-sum multiplication and coset additivity. The [roadmap](theta-research-roadmap.md) records failed converses and a candidate publication question. All general GRH statements remain upstream claims.
* Audit finding: the existing guarded-domain implementation may enforce more conditions than equality of final composites. For final equality feed the rows of the final difference into integral_kernel. Use the induced Gram for intrinsic filtration; an intersection with ambient stages may have a different flag.

## CLIV checkpoint

PR #269 merged at 7bb822ba1f4c41764e04f0642c8dbe8d76528cac with successful checks. Both repositories had no open PRs at the next audit. CLIV branch research/theta-fiber-sum builds on that merge. [Live PR, commits, reviews and CI](https://github.com/kummahiih/python-lattice-filtration-equations/pulls?q=is%3Apr+head%3Aresearch%2Ftheta-fiber-sum).

* [CLIV](theta-fibers.md) gives the formal shifted-fiber identity, an exact bounded implementation for ranks 1–4, and the least unshifted exponent where the split product differs, including the excess multiplicity. The Gaussian mass equality criterion has verified prior art in Claim 1.3.1 of Stephens-Davidowitz. No novelty assessment of the coefficient locator is complete.
* Independent controls include a sheared rank-four lattice with a rational shift and a direct rectangular enumeration. The current Lean build checks a binary polynomial identity and finite summation with multiplicity. The general coefficient proof is in prose. The binary counterexample also disproves coefficientwise domination by the split product. A quarter-shift counterexample shows that the unshifted splitting criterion fails for translated full series.
* Local verification passed 832 Python 3.12 tests and the pinned Lean 4.34 build. The PR linked above records the hosted Python 3.10 and 3.12 jobs, dependency audits, executable documentation and Lean for the submitted commit.
* [Source index](theta-source-index.md) now constructs an exact finite matched-test square over the field of two elements. It verifies all matched basis tests and identifies both the scalar and the invisible zero-input directions. It is a model of the finite predicate.

## CLV checkpoint, 14 December 2026

PR #270 merged at ba75c4e7cd8d8417b0665187d43ab6c626487cc2 with green checks. The next audit included PR #271's mathematics map and started from 0de63c8766af0e2f2c59694499227df0c1732ee8. Both user repositories had no open PRs at the audit. The category repository remained at 89b692af5b861c19be0add210ed5a9253811ea1e; use the lattice project's pinned dependency for tests. [CLV PR, commits, merge and checks](https://github.com/kummahiih/python-lattice-filtration-equations/pulls?q=is%3Apr+head%3Aresearch%2Fweighted-kernel-composition).

* [CLV](weighted-kernels.md) implements finite positive rational measures, typed kernel multiplication, identity, evaluation, minimal denominator verification, and exact and congruence domains. The orbit paths have identical final matrices on all three input basis vectors and integral-source index two. Sampling one orbit representative instead gives an equalizer of rank two.
* [Finite block calculation](theta-square-blocks.md) constructs a SquareLaw with functions on 2-by-3 matrices and 3-vectors over the two-element field. It derives the order-six factor and the free-block cardinality two separately; direct finite evaluation gives 162 on each side.
* Proof status: classical finite linear algebra and orbit-stabilizer, with a written construction for the upstream finite predicate. Local Lean targets finite integer scaling and cancellation only. Python tests check independent nested sums, basis-vector agreement, certificates, invalid inputs and degenerate maps. Local Python 3.12 passed 840 tests and the pinned Lean build passed 67 jobs. Use the linked PR for the exact-head CI matrix, doctests, examples, dependency audits and Lean. The local model has no GRH or automorphic proof obligation discharged by a matrix test.

## Next increment

The complete-chain integrality calculation is included in CLV. It stacks primitive row congruences on cumulative maps and verifies the index-six example, the index-three endpoint and pullback, and the arbitrary-gap scalar family. [PR #272](https://github.com/kummahiih/python-lattice-filtration-equations/pull/272) records exact-head checks.

Construct a genuine span of finite action groupoids. Compute its operator by enumerating objects and isomorphisms in a weak pullback, compare with two independently evaluated kernels, and record the precise cardinality convention used. Start with a trivial action and a free action of the two-element group, then use an intermediate object with nontrivial stabilizer. Check whether the operator on isomorphism classes loses span information. Compare the chosen normalization with Baez, Hoffnung and Walker before interpreting automorphism weights categorically.

Longer term, follow phases III–IX and the publication gates in the roadmap. The author’s inverse optimizer starts with a prescribed flag and fixed metric. The question of extracting a flag from theta coefficients or automorphic data remains open here.
