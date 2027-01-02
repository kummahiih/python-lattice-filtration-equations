# Research papers

[Repository home](../README.md) · [Published papers](#published-papers) · [Other manuscripts](#other-manuscripts) · [Zenodo archives](#zenodo-archives) · [Sources and examples](#sources-and-examples)

## Published papers

Pauli Rikula · *certXiv: Journal of Certified and Reproducible Science* · 2026–2027

Each title links to the journal article. Where a Zenodo DOI is listed, it points to the same edition as the PDF, even when the version numbers differ. The code links point to the revisions checked by certXiv.

| Article | PDF | Zenodo DOI | Code |
| --- | --- | --- | --- |
| [Can a lattice filtration improve channel pruning?](https://certxiv.org/abs/certxiv:2701.00007v1) | [v1](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf) | — | [Lean 4](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58) |
| [Finite price certificates for canonical lattice stages](https://certxiv.org/abs/certxiv:2612.00235v1) | [v1](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf) | — | [Lean 4](https://github.com/kummahiih/lattice-stage-price-certificates-lean/tree/d81802fcf7cdda21e3b9ec4effc7276d638861f3) |
| [When can matroid representations be combined freely?](https://certxiv.org/abs/certxiv:2612.00232v1) | [v1](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf) | — | [Lean 4](https://github.com/kummahiih/matroid-representation-compatibility-lean/tree/f3bd9178f178acb9d3b33167e50b8a9e759ba8e1) |
| [Which canonical lattice stages are forced by coordinate observations?](https://certxiv.org/abs/certxiv:2612.00231v1) | [v1](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf) | — | [Lean 4](https://github.com/kummahiih/forced-lattice-stages-lean/tree/19861543b5d62e126016d1eae1be91f22d27f166) |
| [Coordinate excess entropy and the canonical filtration of a Euclidean lattice](https://certxiv.org/abs/certxiv:2612.00225v2) | [v2](https://certxiv.org/pdf/certxiv:2612.00225v2.pdf) | — | [Lean 4](https://github.com/kummahiih/coordinate-excess-entropy-lean/tree/f40660697751965c05fb87b21e1d7a5692984894) |
| [Cancelling the main height at the selected rank in the shortened Alpöge–Claude argument](https://certxiv.org/abs/certxiv:2612.00210v2) | [v2](https://certxiv.org/pdf/certxiv:2612.00210v2.pdf) | — | [Lean 4](https://github.com/kummahiih/grh-lean-selected-rank/tree/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe) |
| [Local-to-Global Obstructions in Tensor Filtrations and Digital Filter Cascades](https://certxiv.org/abs/certxiv:2612.00183v2) | [v2](https://certxiv.org/pdf/certxiv:2612.00183v2.pdf) | [v2](https://doi.org/10.5281/zenodo.25693330) | [Lean 4](https://github.com/kummahiih/tensor-cascade-obstructions/tree/4f97313daf4a30ddcd1b557a48491f3ec37b88ab) |
| [Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains](https://certxiv.org/abs/certxiv:2612.00067v4) | [v4](https://certxiv.org/pdf/certxiv:2612.00067v4.pdf) | [v4](https://doi.org/10.5281/zenodo.25517259) | [Lean 4](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5) |
| [Online lattice geometry of words: Level-two Simon congruence, roots and exact invariants](https://certxiv.org/abs/certxiv:2612.00054v3) | [v3](https://certxiv.org/pdf/certxiv:2612.00054v3.pdf) | — | [Lean 4 and Python](https://github.com/kummahiih/online-word-lattice-lean/tree/e131c35d852d76ed5b29970be0146c503a45eeb2) |
| [Canonical filtrations of dyadic sieve probability roots](https://certxiv.org/abs/certxiv:2612.00136v2) | [v2](https://certxiv.org/pdf/certxiv:2612.00136v2.pdf) | [v2](https://doi.org/10.5281/zenodo.25516844) | [Lean 4](https://github.com/kummahiih/lattice-root-probability-prime-sieve/tree/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f) |
| [Moving sieve boundaries and the mean square of the Riemann zeta function](https://certxiv.org/abs/certxiv:2612.00135v3) | [v3](https://certxiv.org/pdf/certxiv:2612.00135v3.pdf) | [v3](https://doi.org/10.5281/zenodo.25516861) | [Lean 4](https://github.com/kummahiih/Probability-root-prime-sieve/tree/54971a57f58fbe4b9c215ddd28e9f8385d13bf89) |
| [Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements](https://certxiv.org/abs/certxiv:2612.00128v4) | [v4](https://certxiv.org/pdf/certxiv:2612.00128v4.pdf) | [v4](https://doi.org/10.5281/zenodo.25517082) | [Lean 4](https://github.com/kummahiih/prime-sieve-functions/tree/2139568cdf086313be0a2c6f37333c6ac2a94167) |
| [Quantum Error Correction on Least-Prime-Factor Supports](https://certxiv.org/abs/certxiv:2612.00131v4) | [v4](https://certxiv.org/pdf/certxiv:2612.00131v4.pdf) | [v4](https://doi.org/10.5281/zenodo.25693319) | [Lean 4](https://github.com/kummahiih/quantum-sieve-verification/tree/723a530f8e72829809d457c7481656d7cbb1c451) |

certXiv records **TCB-0** Lean replays for all thirteen editions above. *Online lattice geometry of words* also has a **TCB-2** Python replay. See [sources and examples](#sources-and-examples) for the scope of each check.

To check the table against live journal records, run `python -I -S ci/check_paper_editions.py` from the repository root. The [checker](../ci/check_paper_editions.py) compares current versions, PDF hashes, proof repositories and recorded TCB-0 commits. It also checks direct, commit-pinned GitHub LaTeX links on the corresponding journal lines. Local manuscript links, archive DOIs and mathematical claims require separate review.

<a name="related-manuscripts"></a>
<a name="collection-draft"></a>
<a name="checksums-category-equations-and-cutoff-recovery"></a>
<a name="finite-list-recovery-from-a-rational-observation"></a>
<a name="finite-size-bias-in-stationary-coincidences-on-the-divisibility-graph"></a>

## Other manuscripts

Each title opens a PDF. The collection draft *Category equations and their roots* brings together six of the published papers.

| Manuscript | Files | Worked examples |
| --- | --- | --- |
| [Category equations and their roots](category-equations/category-equations.pdf) | [Source and build](category-equations/README.md) | [CCIV](../doc/category-equation-roots.md) · [Root checks](category-equations/root_replay.py) |
| [Finite-list recovery from a rational observation](tied-roots/tied-roots.pdf) | [LaTeX](tied-roots/tied-roots.tex) · [Guide](tied-roots/README.md) | [CCVI](../doc/tied-roots.md) · [Record codec](tied-roots/integrity.py) · [Assignment decoder](tied-roots/incidence.py) |
| [Sharp Bounds for Majority Obstructions in Prime-Divisor Assignment Fibres](sieve-certificates/sieve-certificates.pdf) | [Source and checks](sieve-certificates/README.md) · [Notes](sieve-certificates/certxiv.md) | [Checksum](sieve-certificates/README.md#try-a-checksum) · [Lean proofs](https://github.com/kummahiih/exact-cutoff-classification/tree/ce528c49393a412f086faf1d2f3b515d956cfae8) |
| [Finite-size bias in stationary coincidences on the divisibility graph](divisibility-walk/divisibility-walk.pdf) | [LaTeX](divisibility-walk/divisibility-walk.tex) · [Guide](divisibility-walk/README.md) | [Chapter](../doc/divisibility-walk.md) · [Replay](../verify_divisibility_walk.py) |

For background, see [strong components and assignment recovery](../doc/component-roots.md) and [related work on sieve equations](../neighbors.md#sieve-equations-alternating-cycles-and-short-witnesses).

## Zenodo archives

For a specific edition, use a **version DOI** from the [published papers](#published-papers) or earlier Zenodo versions below. A **concept DOI** follows the latest deposit in one Zenodo series. Some papers have more than one series. The paper names below lead to source files and examples.

| Paper | Earlier certXiv editions | Earlier Zenodo versions | Concept DOIs by Zenodo version |
| --- | --- | --- | --- |
| [Channel pruning](#can-a-lattice-filtration-improve-channel-pruning) | — | — | — |
| [Finite price certificates](#finite-price-certificates-for-canonical-lattice-stages) | — | — | — |
| [Matroid representations](#when-can-matroid-representations-be-combined-freely) | — | — | — |
| [Forced lattice stages](#which-canonical-lattice-stages-are-forced-by-coordinate-observations) | — | — | — |
| [Coordinate excess entropy](#coordinate-excess-entropy-and-the-canonical-filtration-of-a-euclidean-lattice) | [v1](https://certxiv.org/abs/certxiv:2612.00225v1) | — | — |
| [Selected rank](#cancelling-the-main-height-at-the-selected-rank) | [v1](https://certxiv.org/abs/certxiv:2612.00210v1) | — | — |
| [Tensors and cascades](#local-to-global-obstructions-in-tensor-filtrations-and-digital-filter-cascades) | [v1](https://certxiv.org/abs/certxiv:2612.00183v1) | — | [v2](https://doi.org/10.5281/zenodo.25693329) |
| [Arithmetic control](#arithmetic-control-of-canonical-filtrations-in-lattice-agreement-domains) | [v3](https://certxiv.org/abs/certxiv:2612.00067v3) · [v2](https://certxiv.org/abs/certxiv:2612.00067v2) · [v1](https://certxiv.org/abs/certxiv:2612.00067v1) | [v2](https://doi.org/10.5281/zenodo.25158318) · [v1](https://doi.org/10.5281/zenodo.25157487) | [v4](https://doi.org/10.5281/zenodo.25517258) · [v1–v2](https://doi.org/10.5281/zenodo.25157486) |
| [Word lattices](#online-lattice-geometry-of-words) | [v2](https://certxiv.org/abs/certxiv:2612.00054v2) · [v1](https://certxiv.org/abs/certxiv:2612.00054v1) | [v3](https://doi.org/10.5281/zenodo.24988676) · [v2](https://doi.org/10.5281/zenodo.24966040) · [v1](https://doi.org/10.5281/zenodo.24938394) | [v1–v3](https://doi.org/10.5281/zenodo.24938393) |
| [Dyadic sieve roots](#canonical-filtrations-of-dyadic-sieve-probability-roots) | [v1](https://certxiv.org/abs/certxiv:2612.00136v1) | — | [v2](https://doi.org/10.5281/zenodo.25516843) |
| [Moving sieve boundaries](#moving-sieve-boundaries-and-the-mean-square-of-the-riemann-zeta-function) | [v2](https://certxiv.org/abs/certxiv:2612.00135v2) · [v1](https://certxiv.org/abs/certxiv:2612.00135v1) | — | [v3](https://doi.org/10.5281/zenodo.25516860) |
| [Ordered prime sieves](#reconstructing-ordered-prime-sieves-from-stationary-random-walk-agreements) | [v3](https://certxiv.org/abs/certxiv:2612.00128v3) · [v2](https://certxiv.org/abs/certxiv:2612.00128v2) · [v1](https://certxiv.org/abs/certxiv:2612.00128v1) | [v1](https://doi.org/10.5281/zenodo.25419852) | [v4](https://doi.org/10.5281/zenodo.25517081) · [v1](https://doi.org/10.5281/zenodo.25419851) |
| [Quantum error correction](#quantum-error-correction-on-least-prime-factor-supports) | [v3](https://certxiv.org/abs/certxiv:2612.00131v3) · [v2](https://certxiv.org/abs/certxiv:2612.00131v2) · [v1](https://certxiv.org/abs/certxiv:2612.00131v1) | [v3](https://doi.org/10.5281/zenodo.25516976) · [v1](https://doi.org/10.5281/zenodo.25420109) | [v3–v4](https://doi.org/10.5281/zenodo.25516975) · [v1](https://doi.org/10.5281/zenodo.25420108) |

Zenodo numbers editions independently. For word lattices, Zenodo v3 matches certXiv v2 and Zenodo v2 matches certXiv v1. For ordered prime sieves, Zenodo v1 matches certXiv v3.

## Sources and examples

### Can a lattice filtration improve channel pruning?

[certXiv v1](https://certxiv.org/abs/certxiv:2701.00007v1) · [PDF](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf) · [Cite this article](https://certxiv.org/cite/certxiv:2701.00007v1.bib) · [Lean 4](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58) · [TCB-0 replay](https://certxiv.org/objects/verifications/job-f9d866b177b5/RHQDIYPEEDHOICEASQ73BXN75O/report.json) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2701.00007/editions/1/evidence)

[Chapter CCXXVIII](../doc/neural-compression.md) compares a lattice order with individual deletion scores. [Theorem 5](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf#page=7) finds the best nested path among the two choices at each budget subject to the score baseline. [Theorem 8](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf#page=9) bounds the arithmetic cost of both guards.

certXiv checked the Lean declarations for all 43 [author-mapped claims](https://github.com/kummahiih/guarded-lattice-pruning-lean/blob/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1-claims.json) at [`866414764a23`](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58). The [pretrained CNN results](neural-pruning/README.md) are separate measurements. The [publication files](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58/publication) include the TeX source, reference list and standalone archive.

### Finite price certificates for canonical lattice stages

[Journal v1](https://certxiv.org/abs/certxiv:2612.00235v1) · [PDF](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00235v1.bib) · [Lean 4](https://github.com/kummahiih/lattice-stage-price-certificates-lean/tree/d81802fcf7cdda21e3b9ec4effc7276d638861f3) · [Verification report](https://certxiv.org/objects/verifications/job-22231c382156/YMEPM6U234O57RAHIFEFTBVMUL/report.json) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00235/editions/1/evidence)

[Chapter CCXXVII](../doc/forced-stages.md#why-a-single-price-can-fail) shows how a stage can be forced even when no single price works for every lattice. [Theorem 1.1](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=2) gives the length of a shortest list that works across the family. [Section 9.1](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=22) shows why the example needs two prices even though covering the compatible pairs takes 81 rectangles.

The journal reports that the TCB-0 replay at `d81802fcf7cd` checked the named declaration for all 52 listed claims. [Section 13](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=28) distinguishes the hypotheses supplied by the lattice arguments. Use this edition and its verification report. The journal [withdrew the duplicate at the author’s request](https://certxiv.org/api/v1/papers/certxiv:2612.00233/notices) for duplication alone.

### When can matroid representations be combined freely?

[Journal v1](https://certxiv.org/abs/certxiv:2612.00232v1) · [PDF](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00232v1.bib) · [Lean 4](https://github.com/kummahiih/matroid-representation-compatibility-lean/tree/f3bd9178f178acb9d3b33167e50b8a9e759ba8e1) · [Verification report](https://certxiv.org/objects/verifications/job-46cd5aff21e6/7S6JXYOYSFZTVPWCDMLHJJX7CA/report.json) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00232/editions/1/evidence)

[Theorem A](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=3) answers the [question at the end of the forced stages paper](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=22). Over a prime field, a representation of the restriction and one of the contraction extend together precisely when their sets of boundary certificates intersect. [Section 10](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=16) explains when the two worst slope bounds can be attained together.

The TCB-0 replay at `f3bd9178f178` matched all 18 author mappings to kernel-checked Lean declarations. [Section 17](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=24) separates the verified rank criterion and supporting results from the written matroid and lattice arguments.

### Which canonical lattice stages are forced by coordinate observations?

[Journal v1](https://certxiv.org/abs/certxiv:2612.00231v1) · [PDF](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00231v1.bib) · [Lean 4](https://github.com/kummahiih/forced-lattice-stages-lean/tree/19861543b5d62e126016d1eae1be91f22d27f166) · [Verification report](https://certxiv.org/objects/verifications/job-6ec87626acef/JR2MSORG64W4OBLXVTMH2IWCI6/report.json) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00231/editions/1/evidence)

[Chapter CCXXVII](../doc/forced-stages.md) works through the [seven readings](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=4) that force a plane and the [two price intervals](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=5) that have no common price. The [compatibility theorem](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=10) determines which sides can occur in the same lattice. The [follow-up paper](#when-can-matroid-representations-be-combined-freely) treats the prime-field case.

The TCB-0 replay at `19861543b5d6` matched all seven author mappings to kernel-checked Lean declarations. [Page 23](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=23) explains the dual-slope formulation and the written argument relating it to the canonical polygon.

Earlier research note · [PDF](forced-stages/forced-stages.pdf) · [LaTeX](forced-stages/forced-stages.tex)

### Coordinate excess entropy and the canonical filtration of a Euclidean lattice

[Journal v2](https://certxiv.org/abs/certxiv:2612.00225v2) · [PDF](https://certxiv.org/pdf/certxiv:2612.00225v2.pdf) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00225v2.bib) · [Lean 4](https://github.com/kummahiih/coordinate-excess-entropy-lean/tree/f40660697751965c05fb87b21e1d7a5692984894) · [Verification report](https://certxiv.org/objects/verifications/job-ab4bea3010ba/LTKMDFOC5G4KZO24QNNG2GR4T2/report.json) · [Claim evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00225/editions/2/evidence)

[Chapter CCXXVI](../doc/coordinate-excess-entropy.md) compares a fixed coordinate budget with a price per coordinate. The [general recovery theorem](../doc/structural-recovery.md#2-restriction-and-stability) explains why contact at a vertex determines a stage. Section 7.1 of v2 shows that both bounds on the maximum information loss can be strict.

The TCB-0 replay checked the Lean proofs at `f40660697751`. All 20 claims link to exact passages, including 15 with checked declarations. [Section 9](https://certxiv.org/pdf/certxiv:2612.00225v2.pdf#page=11) specifies the hypotheses and the written Euclidean and probabilistic arguments. The manuscript bundled with the proof commit is the first edition.

Earlier edition · [Journal v1](https://certxiv.org/abs/certxiv:2612.00225v1) · [PDF](https://certxiv.org/pdf/certxiv:2612.00225v1.pdf)

### Cancelling the main height at the selected rank

[Journal v2](https://certxiv.org/abs/certxiv:2612.00210v2) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00210v2.bib) · [Verification report](https://certxiv.org/objects/verifications/job-dc9a3823da0c/RY7567ZNGNL3IR75FYW5UBJFMB/report.json) · [PDF in this repository](https://github.com/kummahiih/python-lattice-filtration-equations/blob/87c6d396bdbb19a47c717451716e2ab17a9e35e3/paper/selected-rank/selected-rank.pdf) · [LaTeX](https://github.com/kummahiih/python-lattice-filtration-equations/blob/87c6d396bdbb19a47c717451716e2ab17a9e35e3/paper/selected-rank/selected-rank.tex)

The [sieve and category equation](selected-rank/README.md#start-with-the-ordered-sieve) explain what a new row contributes. See [CCXXV](../doc/gram-floor.md), the [comparison of the two arithmetic arguments](../research/upstream/editions.md), the [proof guide](selected-rank/README.md#from-the-paper-to-lean) and the [mathematical review](selected-rank/review.md).

Earlier edition · [Journal v1](https://certxiv.org/abs/certxiv:2612.00210v1) · [PDF](https://certxiv.org/pdf/certxiv:2612.00210v1.pdf) · [Source](https://github.com/kummahiih/python-lattice-filtration-equations/tree/c698add7cf99809106f1b93c9018c9c872473bc4/paper/selected-rank) · [Lean 4](https://github.com/kummahiih/grh-lean-selected-rank/tree/e38634f2af87e9525de9690fab08334c81bb32b2) · [Verification report](https://certxiv.org/objects/verifications/job-cbaf8588b021/A7BRJZXH3IQZGY2TYJHHPKS5Z2/report.json)

### Local-to-Global Obstructions in Tensor Filtrations and Digital Filter Cascades

[Journal v2](https://certxiv.org/abs/certxiv:2612.00183v2) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00183v2.bib) · [Verification report](https://certxiv.org/objects/verifications/job-215d008e2f34/2MK2I6TEDVAS3D4BPQJ7CRQE6F/report.json) · [LaTeX](https://github.com/kummahiih/tensor-cascade-obstructions/blob/66c2d5ec1f20f9070cd1c433d06b49aa4fd73f00/paper/tensor-cascade-obstructions.tex)

[Section 7.1 and Table 1](https://certxiv.org/pdf/certxiv:2612.00183v2.pdf#page=13) describe the longer catalogue results. The [replayed commit](https://github.com/kummahiih/tensor-cascade-obstructions/tree/4f97313daf4a30ddcd1b557a48491f3ec37b88ab) contains an earlier manuscript. The linked LaTeX and [matching PDF](https://github.com/kummahiih/tensor-cascade-obstructions/blob/66c2d5ec1f20f9070cd1c433d06b49aa4fd73f00/paper/tensor-cascade-obstructions-v2.pdf) match the [journal digests](https://certxiv.org/api/v1/papers/certxiv:2612.00183/editions/2/evidence).

Explore [tensor subgrids](../doc/tensor-subgrids.md), [arithmetic rewrites](../doc/arithmetic-rewrites.md) and [signed recombination](../doc/additive-rewrites.md). The [survey](../doc/local-to-global.md) relates the two obstruction problems.

<details>
<summary>Original tensor and cascade paper (v1)</summary>

[PDF](https://certxiv.org/pdf/certxiv:2612.00183v1.pdf) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00183v1.bib) · [LaTeX](https://github.com/kummahiih/tensor-cascade-obstructions/blob/086d0231135a2f34b6c8d5536add441bb55227ae/paper/tensor-cascade-obstructions.tex) · [Proofs cited in §7](https://github.com/kummahiih/tensor-cascade-obstructions/tree/247ca5ffb8c1a1932b974f2922ad32ddbebe7b9b) · [Replay instructions](https://github.com/kummahiih/tensor-cascade-obstructions/blob/086d0231135a2f34b6c8d5536add441bb55227ae/README.md#reproduce-the-proofs) · [Proof scope](https://certxiv.org/pdf/certxiv:2612.00183v1.pdf#page=11)

</details>

<a name="active-research-track--arithmetic-control-of-canonical-filtrations"></a>
<a name="version-4"></a>

### Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains

[Journal v4](https://certxiv.org/abs/certxiv:2612.00067v4) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00067v4.bib) · [Verification report](https://certxiv.org/objects/verifications/job-4b130bac6351/YBX7CYK3H5QOZ2TE3JQKF2L775/report.json) · [Local PDF](arithmetic-control-v4/arithmetic-flag-control-v4.pdf) · [LaTeX](arithmetic-control-v4/arithmetic-flag-control-v4.tex) · [Build guide](arithmetic-control-v4/README.md)

[Research follow-up CCXXIX](../doc/arithmetic-persistence.md#12-sources-proof-scope-and-paper-potential)
compares the exact-flag count with preservation along entire chains,
allowing new stages. It also relates the forced-stage and finite-price
criteria to prescribed quotient types.

Follow the [research roadmap](../doc/arithmetic-flag-control-roadmap.md) from prescribed directions to marked flags. Compare the [claim map](arithmetic-control-v4/arithmetic-v4-claims.json), [Lean statements](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean/AClaims.lean) and [review notes](arithmetic-control-v4/README.md#ai-review).

<details>
<summary>Arithmetic control v1–v3, verification bundles and background</summary>

#### Version 3

[PDF](arithmetic-control-v3/arithmetic-flag-control-v3.pdf) · [LaTeX](arithmetic-control-v3/arithmetic-flag-control-v3.tex) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00067v3.bib) · [Replay guide](arithmetic-control-v3/README.md) · [Verified revision](https://github.com/kummahiih/python-lattice-filtration-equations/tree/b7c4ba89bc7e90e37776dccde0c77d6605c20f75) · [Report](https://certxiv.org/objects/verifications/job-fbc7471fc98e/BBIDU5NYWWVF32QIJLOCEXGHGD/report.json)

#### Version 2

[PDF](arithmetic-flag-control-v2.pdf) · [LaTeX](arithmetic-flag-control-v2.tex) · [References](references-v2.bib) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00067v2.bib) · [Revision notes](arithmetic-flag-control-v2-revision.md) · [Verification ZIP](arithmetic-flag-control-verification-v2.zip) · [Archived companion](https://github.com/kummahiih/arithmetic-flag-control-verification/tree/0bce6c846559224ba9ab107fb7efaadcad677882)

Extract the ZIP into a separate directory and run `python -B check_bundle.py` there with Python 3.10 or later. This checks file integrity and citation keys, runs all three scripts and compares the output.

ZIP SHA-256 `d0b1a606365d3c8e31002586d5dc5e922b418e59ff0fb9afa49684302a26056d`

The [container replay](https://certxiv.org/objects/verifications/job-a025eff9ffa3/YXRT2J57XA2MU2LAKZ47XHELSD/report.json) and [GitHub Actions replay](https://certxiv.org/objects/verifications/job-1254892fe8e3/ZGOK2M6NTFTJEWBUU45LFGSR6G/report.json) ran the finite checks at [this companion revision](https://github.com/kummahiih/arithmetic-flag-control-verification/tree/ba35705b50e31ff6139069ee51ff5aaee38122d1).

#### Version 1 and background

[Manuscript](arithmetic-flag-control-draft.md) · [LaTeX](arithmetic-flag-control.tex) · [Bibliography](arithmetic-flag-control-references.bib) · [Renderer](render_manuscript.py) · [Standalone verifier](../verify_arithmetic_flag_control.py) · [Verification record and hashes](arithmetic-flag-control-verification.md)

Run `python -B verify_arithmetic_flag_control.py` from the repository root to reproduce the finite examples, lift counts and stability witnesses.

- **Chapters** · [Agreement domains](../doc/arithmetic-agreement.md) · [Planar index](../doc/arithmetic-flag-control.md) · [Complete flags](../doc/complete-flag-control.md) · [Partial flags](../doc/partial-flag-control.md) · [Mixed blocks](../doc/block-flag-control.md) · [Stability](../doc/stability-certificates.md) · [Existence](../doc/stable-sublattice-existence.md) · [CLI](../doc/general-flag-control.md)
- **Development** · [Manuscript plan](arithmetic-flag-control-outline.md) · [Literature](arithmetic-flag-control-literature.md) · [Editorial review](arithmetic-flag-control-editorial-review.md) · [Proof audit](arithmetic-flag-control-proof-audit.md) · [Continuation](../doc/continuation-prompt.md)
- **Checks** · [PR #258](https://github.com/kummahiih/python-lattice-filtration-equations/pull/258) · [PR #264](https://github.com/kummahiih/python-lattice-filtration-equations/pull/264) · [Companion PR #2](https://github.com/kummahiih/arithmetic-flag-control-verification/pull/2)

</details>

<a name="external-validation-certxiv"></a>

### Online lattice geometry of words

[Journal v3](https://certxiv.org/abs/certxiv:2612.00054v3) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00054v3.bib) · [LaTeX](https://github.com/kummahiih/online-word-lattice-lean/blob/e131c35d852d76ed5b29970be0146c503a45eeb2/paper/online-word-lattices.tex) · [Lean replay](https://certxiv.org/objects/verifications/job-e5959811727d/EJ2YJB7MK3NQBOPQPFSYMWZNJU/report.json) · [Python replay](https://certxiv.org/objects/verifications/job-9b40c5c84671/42P6VMIJQACTYRK7ECN5LS6MJX/report.json)

In the [27 December edition](https://certxiv.org/api/v1/papers/certxiv:2612.00054/editions/3/evidence), [`WordLattice.all_prefixes`](https://github.com/kummahiih/online-word-lattice-lean/blob/e131c35d852d76ed5b29970be0146c503a45eeb2/WordLattice/Correctness.lean#L36-L48) relates the Lean streaming fold to the position-defined Gram for every prefix. It gives the determinant, the empty answer and an attained squared minimum for nonempty prefixes. The [Python checks](https://github.com/kummahiih/online-word-lattice-lean/tree/e131c35d852d76ed5b29970be0146c503a45eeb2#computational-checks) test a separate implementation and include `verify_growth.py`. The local files below belong to journal v2, also called Zenodo preprint v3.

[Journal v2](https://certxiv.org/abs/certxiv:2612.00054v2) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00054v2.bib) · [Python snapshot](https://github.com/kummahiih/online-word-lattice-verification/tree/da1286352aacd66cb896fe2a86dc48ab40957958) · [Verification report](https://certxiv.org/objects/verifications/job-d28fd738200e/PFZJOIEGSJH5L3IOU3ARQJZNP2/report.json) · [Local PDF](online-word-lattices-v3.pdf) · [LaTeX](online-word-lattices-v3.tex) · [References](references-v3.bib) · [Verifier](../verify_word_lattice.py)

Run the shared finite checks from the repository root with the Python standard library. The additional growth checks are in the v3 verification repository.

```sh
python -B verify_word_lattice.py
```

<details>
<summary>Word lattice examples, replay counts and all three preprints</summary>

#### Version 1 and worked examples

[PDF](online-word-lattices.pdf) · [LaTeX](online-word-lattices.tex) · [Online implementation](../src/lattice_filtration_equations/online_word_lattice.py) · [Optional factors](../doc/optional-factor-lattices.md) · [Structured example](../src/lattice_filtration_equations/structured_svp_examples.py)

```sh
python -m lattice_filtration_equations.online_word_lattice
python -m lattice_filtration_equations.online_word_lattice --verify
python -m lattice_filtration_equations.structured_svp_examples
```

For `abcab`, the outgoing degrees are `(3, 3, 2)`, the compressed Gram diagonal is `(2, 3, 3)` and the squared first minimum is 2. [Chapter CXLI](../doc/simon-congruence.md) compares named level-two relations and paired incidence Grams alongside the [STACS paper](https://doi.org/10.4230/LIPIcs.STACS.2021.34).

#### Version 2 — 8 December 2026

[PDF](online-word-lattices-v2.pdf) · [LaTeX](online-word-lattices-v2.tex) · [References](references.bib) · [Reproducibility bundle](https://zenodo.org/records/24966040)

#### Version 3 — revised after external assessment

The revised verifier checks the named degrees, reconstructed adjacency, both Grams and reversal. The online algorithm is unchanged. The [archived files](https://zenodo.org/records/24988676) have the following SHA-256 checksums.

- PDF `1da2c39e9d00693bdc55b741187373af1258e2dec4d1204cf6703b28696243ce`
- ZIP `945810464033c8e8e79b9616124f2e859d1a1addc4cb79e4baa1563a17ebecd8`

The ZIP provenance note records a different PDF hash. A build from the bundled LaTeX matched all seven rendered pages of the archived PDF.

#### Offline reproducibility artifact (Zenodo v3, journal v2)

The [companion repository](https://github.com/kummahiih/online-word-lattice-verification) and [CI run](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/48174085564) for [PR #238](https://github.com/kummahiih/python-lattice-filtration-equations/pull/238) document the finite checks. The verifier uses independent adjacency, dense Gram, determinant and bounded enumeration checks. Its conclusions apply to the tested cases.

| Check | Count |
| --- | ---: |
| Displayed prefix table rows | 6 |
| Words over three letters, lengths 0–6 | 1,093 |
| Nonempty prefix checks, with repetitions | 6,015 |
| Distinct ordered dense Grams | 21 |
| Named level-two congruence classes | 152 |
| Fixed-frame degree, adjacency, paired-Gram and reversal checks | 1,093 |
| Additional capacity-control prefixes | 22 |

</details>

<a name="sieve-papers"></a>

### Canonical filtrations of dyadic sieve probability roots

[Journal v2](https://certxiv.org/abs/certxiv:2612.00136v2) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00136v2.bib) · [Verification report](https://certxiv.org/objects/verifications/job-34b51393c60c/3Y3VOCRXLNNPSMZTZK7NJZERLT/report.json) · [Local PDF](root-tower/root-tower.pdf) · [LaTeX](root-tower/root-tower.tex) · [Proof guide](root-tower/README.md)

[Chapter CXCV](../doc/root-tower.md) · [Claim map](https://github.com/kummahiih/lattice-root-probability-prime-sieve/blob/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f/CLAIM_MAP.md) · [Lean statements](../lean/LatticeFiltration/Claims.lean) · [Lattice replay](../verify_root_tower.py) · [Walker replay](../verify_observables.py) · [Literature](root-tower/literature.md) · [References](root-tower/references.bib)

### Moving sieve boundaries and the mean square of the Riemann zeta function

[Journal v3](https://certxiv.org/abs/certxiv:2612.00135v3) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00135v3.bib) · [Verification report](https://certxiv.org/objects/verifications/job-1f25d0aef6fc/HPZYVAEEA3UM5YO2SSTVITQMUG/report.json) · [Local PDF](sieve-mean-square/sieve-mean-square.pdf) · [LaTeX](sieve-mean-square/sieve-mean-square.tex) · [Guide](sieve-mean-square/README.md)

[Chapter CXCIII](../doc/sieve-mean-square.md) · [Claim map](sieve-mean-square/CLAIM_MAP.md) · [Evidence](sieve-mean-square/EVIDENCE.md) · [Verification ZIP](sieve-mean-square/sieve-mean-square-verification.zip) · [Literature](sieve-mean-square/literature.md)

[Chapter CXCVI](../doc/critical-scale.md) follows up on both sieve papers with a [Python example](../src/lattice_filtration_equations/critical_scale.py) and a [finite Lean model](../lean/LatticeFiltration/Sieve/CriticalScale.lean).

### Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements

[Journal v4](https://certxiv.org/abs/certxiv:2612.00128v4) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00128v4.bib) · [Verification report](https://certxiv.org/objects/verifications/job-a0a214638d30/PSTQIPGBB2JXN7VHS5JOE2CTLW/report.json) · [Local PDF](sieve-family-v4/sieve-family.pdf) · [LaTeX](sieve-family-v4/sieve-family.tex) · [Build guide](sieve-family-v4/README.md) · [CI run](https://github.com/kummahiih/prime-sieve-functions/actions/runs/51406218218)

<a name="the-riemann-zeta-function-as-an-invariant-of-ordered-prime-sieve-pruning"></a>

The first edition appeared as [*The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning*](sieve-family/sieve-family.pdf). The title changed in v2.

<details>
<summary>Ordered sieve v1 sources, v3 verifier and related chapters</summary>

[Original guide](sieve-family/README.md) · [LaTeX](sieve-family/sieve-family.tex) · [Claim map](sieve-family/CLAIM_MAP.md) · [Replay](../verify_sieve_family.py) · [v3 PDF](https://certxiv.org/pdf/certxiv:2612.00128v3.pdf) · [v3 Python companion](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d)

[Executable chapter](../doc/sieve-family.md) · [Chapter CXCII](../doc/sieve-amplitudes.md) · [Companion proofs](../doc/sieve-zero-proofs.md) · [Rational certificate](../src/lattice_filtration_equations/sieve_zero_certificate.py)

</details>

### Quantum Error Correction on Least-Prime-Factor Supports

[Journal v4](https://certxiv.org/abs/certxiv:2612.00131v4) · [BibTeX](https://certxiv.org/cite/certxiv:2612.00131v4.bib) · [Verification report](https://certxiv.org/objects/verifications/job-e402c7c9025b/NOMFYBQKHRHGBKCYLI3KGDTG3Y/report.json) · [Chapter CXCI](../doc/sieve-overlap.md) · [CCXX — Overlaps and RH](../doc/orbit-overlap.md)

The [published v4 PDF](https://certxiv.org/pdf/certxiv:2612.00131v4.pdf) supersedes the [v3 journal PDF](https://certxiv.org/pdf/certxiv:2612.00131v3.pdf). This repository preserves the [v3 guide](quantum-sieve/README.md), [PDF](quantum-sieve/quantum-sieve.pdf), [LaTeX](quantum-sieve/quantum-sieve.tex), [verification ZIP](quantum-sieve/Quantum-Sieve-v3.zip) and [v3 companion](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911).

[Back to published papers](#published-papers) · [Repository home](../README.md)
