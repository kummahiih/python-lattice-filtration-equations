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

## CLVI checkpoint, 14 December 2026

PR #272 merged at 1b62050f4fc4a583e907304d78723bd0daead18c. Both repositories started with successful default-branch CI and no open PRs. [CLVI PR, commits, merge and checks](https://github.com/kummahiih/python-lattice-filtration-equations/pulls?q=is%3Apr+head%3Aresearch%2Faction-groupoid-spans).

* [CLVI](action-spans.md) implements finite actions of binary vector groups, equivariant maps, spans, their weak pullbacks, reversal and the BHW operator in full-inverse-image coordinates. Independent counts check free and fixed orbits, gluing-arrow stabilizers, empty apices, nontrivial homomorphisms and equality on integral domains. The mixed composite has diagonal entries 2 and 1. Matching orbit classes alone loses the first factor.
* Classical source: Baez, Hoffnung and Walker, Theorem 36 and Lemma 44. The local proof counts pairs of objects and their middle isomorphisms. The local Lean file proves the binary square rule only. A 16-case family explicitly gives identical operators from inequivalent pullback apices. This is a counterexample to reconstructing a span from all of its evaluated input/output data.
* Local verification passed 847 Python 3.12 tests and the pinned Lean build (67 jobs). Check the linked PR for the tested commit, Python 3.10/3.12 CI, dependency audits, executable documentation and Lean. The local model does not cover arbitrary finite groups or arbitrary functors between the presented groupoids.

### Further CLVI examples

The chapter also works the nonabelian one-object case for the transposition subgroup in the symmetric group on three letters. Enumeration gives double-coset sizes 2 and 4, stabilizers 2 and 1, and composite scalar 3/2. On the three flags of GL(2,2), the distinct off-diagonal orbit operator instead satisfies the finite Hecke relation with parameter two. These are separate worked examples with executable checks.

The [finite Fourier boundary example](theta-fourier-boundary.md) establishes the primitivity obstruction over the two-element field and checks an exact case over the three-element field with the quadratic character, empty N and singleton T. A determinant-one completion proves the matched-test square. An explicit Gauss sum forces the phase, including its sign for the positive trace convention. This is a finite example with a written proof and a cyclotomic-ring doctest, without local Lean formalization.

## CLVII checkpoint, 14 December 2026

[PR #273](https://github.com/kummahiih/python-lattice-filtration-equations/pull/273) passed push and pull-request CI at `5555567578f00bf8c92b1cba3ca5fc94090afd4b` and merged at `ec0d5f839f3deec88b40ac45b759c6e62b4e6c54`. The category repository remained at `89b692af5b861c19be0add210ed5a9253811ea1e` with no open PR at the audit. Retain the existing dependency pin. Check [CLVII PR, commits, merge, reviews and CI](https://github.com/kummahiih/python-lattice-filtration-equations/pulls?q=is%3Apr+head%3Aresearch%2Fternary-fourier-square) for the status of the branch based on that merge.

* [Ternary Fourier square](ternary-fourier.md) reconstructs the singleton-block theorem at the [pinned shorter edition](theta-source-index.md#positive-block-fourier-square). The positive trace and conjugated input give the raw multiplier three times the quadratic Gauss sum. The inverse has squared modulus 1/27 and integral-source index 27.
* The full matched square detects all 130 plane weights. The fixed Fourier chart detects nine. The rank-121 invisible difference lattice and the signed test giving 48 versus zero disprove a converse. The two integer Smith lists, their written proofs and the projected congruence kernels record exactly what reduction modulo powers of three loses.
* Run `python -m lattice_filtration_equations.ternary_fourier` and `python -m unittest discover -s tests -p test_ternary_fourier.py`. Local Python 3.12 passed 854 tests. Lean 4.34 passed 69 jobs. Local Lean proves coefficient arithmetic only. Use the linked exact-head runs for the hosted Python 3.10/3.12 matrix, dependency checks, examples, doctests and Lean. The local argument is finite. The general upstream development has not been rebuilt here.

## CLVIII checkpoint, 14 December 2026

[PR #274](https://github.com/kummahiih/python-lattice-filtration-equations/pull/274) passed push and PR checks at `564c9cd8c7f0b1a06fb3001baf79a8df5ab68904` and merged at `d732c44dc0ae63c22c6a47130e0c6fe0a09f9378`. [CLVIII PR, commits, reviews, integration and CI](https://github.com/kummahiih/python-lattice-filtration-equations/pulls?q=is%3Apr+head%3Aresearch%2Fternary-chart-agreement) tracks the new branch from that merge.

* [Chart recovery](ternary-charts.md) covers the determinant twist, 520 flags, 46 planes visible by permutations and a sharp minimum of 18 charts for all 130 planes. These are additional evaluations of transformed pairs. One chart never implies the others for arbitrary covariant functions.
* All compact probes have Smith factors 1 and 3 of multiplicities 124 and 6. For raw probes the factors 3, 9 and 27 have multiplicities 65, 59 and 6. The proof uses a finite rank 65 calculation independently checked by sparse elimination. The compact modular kernel at three is the classical Grassmann code. See the [source index](theta-source-index.md#grassmann-code-comparison) and the [research ledger](theta-research-roadmap.md).
* Run `python -m lattice_filtration_equations.ternary_charts`. The module constructs bases on the integer differences in plane_keys order, without raising the existing bounded congruence API limits. Local Python 3.12 passed 860 tests and the pinned Lean build passed 71 jobs. Lean covers arithmetic lemmas only. Check the linked PR for the tested commit, Python 3.10/3.12, dependencies, examples, documentation and Lean.
* [ChainNorms proof trace](theta-source-index.md#where-the-fourier-square-enters-the-chain) separates the finite gamma from the exchange scalar. The application uses t equal to five times a positive power of three and Y of size r plus n times t. The singleton model cannot be an instance of those admissible data.

## Next increment

Follow the actual rank jump. Derive and verify the determinant-character matrix Gauss sum over a finite field by column elimination or triangular averaging. Check the positive trace phase and raw free-block factor in ranks two and three by independent direct sums. Separate the finite field case from the actual residue ring. Inspect how the tame-character and squarefree hypotheses interact with a Chinese-remainder decomposition and with the chosen additive character. Compare against the finite and total constants in ChainNorms.lean. Keep this independent of automorphic realization. An alternative arithmetic question is to prove rank 65 conceptually and locate prior art for the chart cover.

Longer term, follow phases III–IX and the publication gates in the roadmap. The author’s inverse optimizer starts with a prescribed flag and fixed metric. The question of extracting a flag from theta coefficients or automorphic data remains open here.
