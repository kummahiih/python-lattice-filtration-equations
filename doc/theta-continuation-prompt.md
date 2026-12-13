# Resume the theta correspondence programme

Begin in kummahiih/python-lattice-filtration-equations. On “please continue”, fetch main, inspect open PRs, their exact head checks and unresolved reviews in this repository and kummahiih/python-category-equations. Read AGENTS.md, this checkpoint, the [roadmap](theta-research-roadmap.md), [pinned source index](theta-source-index.md), [worked example](theta-cosets.md) and historical [lattice research state](continuation-prompt.md). Preserve unrelated work and archived papers. Advance a mathematical increment, test, document, commit, open a PR and merge after required checks pass. Record source assumptions and counterexamples. Keep candidate publication work separate and obtain explicit instruction before submission.

## Checkpoint on 13 December 2026

Initial audit and first Phase II implementation, chapter CLIII, on branch research/theta-coset-shells from 9a9a824c488e6d9ed3975a2874fd480756f57873. Both repositories started with successful main/default-branch runs and no open PRs. [Find this increment's PR, commits, merge and live checks](https://github.com/kummahiih/python-lattice-filtration-equations/pulls?q=is%3Apr+head%3Aresearch%2Ftheta-coset-shells). Use the PR and git history for integration status after this entry was written.

* Exact rational shifted shells use the existing complete dual-Gram box (positive ranks 1–4), sparse coefficients and a candidate budget. The executable example decomposes the integer line by parity. A skew-basis test uses an independent rectangular reference in an isometric chart.
* The full local Python 3.12 suite passed 823 tests against the pinned category dependency. Documentation doctests and the pinned Lean 4.34 build were run. ThetaCosets.parity_shell and parity_chart_unique cover only the line decomposition. The proof of box completeness is mathematical documentation. Hosted tests also cover Python 3.10, dependencies, examples and Lean.
* Classical results reconstructed here include the equalizer universal property, saturation and the finite-index obstruction, orthogonal-sum multiplication and coset additivity. The [roadmap](theta-research-roadmap.md) records failed converses and a candidate publication question. All general GRH statements remain upstream claims.
* Audit finding: the existing guarded-domain implementation may enforce more conditions than equality of final composites. For final equality feed the rows of the final difference into integral_kernel. Use the induced Gram for intrinsic filtration; an intersection with ambient stages may have a different flag.

## Next increment

Compute theta prefixes of the intrinsic stages of a verified mixed-vector equalizer using the inclusion matrices and induced Grams, including rank-zero as the series 1. Compare them with inherited ambient stages in the existing length-reversal example. Check the orthogonal-sum product on a split example and exhibit the failure of uncorrected product factorization for a nonsplit extension. Keep exact versus truncated series equality explicit. Then trace the finite square law to a smallest admissible matched-pair datum, including its scalar and block cardinalities. Build finite weighted kernel composition only after identifying the measures and types.

Longer term, follow phases III–IX and the publication gates in the roadmap. The author’s inverse optimizer starts with a prescribed flag and fixed metric. The question of extracting a flag from theta coefficients or automorphic data remains open here.
