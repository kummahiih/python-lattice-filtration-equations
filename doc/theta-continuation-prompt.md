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

## Next increment

Compose two weighted operators on explicit finite sets using exact rational source and intermediate measures. Use integral numerator and common-denominator certificates and compare both paths on all input basis vectors. Include the order-two stabilizer example, explicit distinction between counts on orbits and on representatives, and an example where applying matched tests loses information. Connect equality of the final matrices to integral_kernel on the final difference. Check whether the integral source for a rational operator is a congruence domain distinct from its exact equalizer. For a closer upstream application, trace nextDatum and sum_eq_nextDatum in their actual larger matrix shapes.

Longer term, follow phases III–IX and the publication gates in the roadmap. The author’s inverse optimizer starts with a prescribed flag and fixed metric. The question of extracting a flag from theta coefficients or automorphic data remains open here.
