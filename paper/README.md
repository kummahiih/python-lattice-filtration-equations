# Research papers

[Repository home](../README.md) · [Tensors and cascades](#local-to-global-obstructions-in-tensor-filtrations-and-digital-filter-cascades) · [Sieve papers](#sieve-papers) · [Related manuscripts](#related-manuscripts) · [Word lattices](#online-lattice-geometry-of-words) · [Arithmetic control](#arithmetic-control-of-canonical-filtrations-in-lattice-agreement-domains)

## Local-to-Global Obstructions in Tensor Filtrations and Digital Filter Cascades

Pauli Rikula · 24 December 2026

A 4×4 tensor order passes every row and column deletion test but fails on the full grid. Reversing three filter sections can require two routes. For positive rational pole odds, two fixed routes and signed integer multipliers suffice for every compatible pair of integral endpoints.

- **Published** · [certXiv:2612.00183v1](https://certxiv.org/abs/certxiv:2612.00183v1) · [PDF](https://certxiv.org/pdf/certxiv:2612.00183v1.pdf) · [Cite v1](https://certxiv.org/cite/certxiv:2612.00183v1.bib) · [LaTeX](https://github.com/kummahiih/tensor-cascade-obstructions/blob/086d0231135a2f34b6c8d5536add441bb55227ae/paper/tensor-cascade-obstructions.tex)
- **Read** · [Tensor subgrids](../doc/tensor-subgrids.md) · [Arithmetic rewrites](../doc/arithmetic-rewrites.md) · [Recombination](../doc/additive-rewrites.md) · [Literature survey](../doc/local-to-global.md)
- **Verify** · [Lean proofs at the revision cited in §7](https://github.com/kummahiih/tensor-cascade-obstructions/tree/247ca5ffb8c1a1932b974f2922ad32ddbebe7b9b) · [Replay instructions](https://github.com/kummahiih/tensor-cascade-obstructions/blob/086d0231135a2f34b6c8d5536add441bb55227ae/README.md#reproduce-the-proofs) · [Proof scope](https://certxiv.org/pdf/certxiv:2612.00183v1.pdf#page=11)

## Collection draft

[**CCIV — Category equations and their roots**](category-equations/category-equations.pdf) brings the six papers below together through the selection equations of Chapters CXCVIII–CCIII. The draft asks when the sieves compatible with a labelled agreement law are exactly the roots of one equation. It is separate from the published editions.

[Worked API chapter](../doc/category-equation-roots.md) · [LaTeX and build instructions](category-equations/README.md) · [Root checks](category-equations/root_replay.py)

## Checksums, category equations and cutoff recovery

[**Sharp Bounds for Majority Obstructions in Prime-Divisor Assignment Fibres**](sieve-certificates/sieve-certificates.pdf) by Pauli Rikula derives the minimum trusted checksum length for one category equation, gives a [runnable byte example](sieve-certificates/README.md#try-a-checksum) and applies the result to prime assignments. It also classifies when a majority obstruction needs five varying children and uses this minimum to filter a tied observation.

[Source and finite checks](sieve-certificates/README.md) · [certXiv working notes](sieve-certificates/certxiv.md) · [Lean proofs and independent audit](https://github.com/kummahiih/exact-cutoff-classification/tree/ce528c49393a412f086faf1d2f3b515d956cfae8) · [Research neighbors](../neighbors.md#sieve-equations-alternating-cycles-and-short-witnesses)

## Finite-list recovery from a rational observation

[Chapter CCVI](../doc/tied-roots.md) asks what a tied sieve root can check. The [standalone paper](tied-roots/tied-roots.pdf) gives a complete inverse and two integrity applications. One protects an instrument record in seven bytes. The other decodes assignments using [strong components](../doc/component-roots.md).

[LaTeX](tied-roots/tied-roots.tex) · [Verification guide](tied-roots/README.md) · [Record codec](tied-roots/integrity.py) · [Assignment decoder](tied-roots/incidence.py)

## Zenodo archives

| Paper | Zenodo versions, newest first |
| --- | --- |
| [Dyadic sieve probability roots](#canonical-filtrations-of-dyadic-sieve-probability-roots) | [v2](https://doi.org/10.5281/zenodo.25516844) |
| [Moving sieve boundaries](#moving-sieve-boundaries-and-the-mean-square-of-the-riemann-zeta-function) | [v3](https://doi.org/10.5281/zenodo.25516861) |
| [Quantum error correction](#quantum-error-correction-on-least-prime-factor-supports) | [v3](https://doi.org/10.5281/zenodo.25516976) · [v1](https://doi.org/10.5281/zenodo.25420109) |
| [Reconstructing ordered prime sieves](#reconstructing-ordered-prime-sieves-from-stationary-random-walk-agreements) | [v1](https://doi.org/10.5281/zenodo.25419852) |
| [Arithmetic control of canonical filtrations](#arithmetic-control-of-canonical-filtrations-in-lattice-agreement-domains) | [v2](https://doi.org/10.5281/zenodo.25158318) · [v1](https://doi.org/10.5281/zenodo.25157487) |
| [Online lattice geometry of words](#online-lattice-geometry-of-words) | [v3](https://doi.org/10.5281/zenodo.24988676) · [v2](https://doi.org/10.5281/zenodo.24966040) · [v1](https://doi.org/10.5281/zenodo.24938394) |

Zenodo and certXiv number versions independently. The quantum paper has separate Zenodo records for certXiv v3 and v1. For ordered prime sieves, Zenodo v1 contains certXiv v3. For word lattices, Zenodo v3 contains certXiv v2.

## Sieve papers

### Canonical filtrations of dyadic sieve probability roots

Two walkers reveal one binary digit at each halving. The lattice distinguishes a run of ones from a run that ends exactly when the row disappears.

- **Published** · [certXiv:2612.00136v2](https://certxiv.org/abs/certxiv:2612.00136v2) · [PDF](https://certxiv.org/pdf/certxiv:2612.00136v2.pdf) · [Cite v2](https://certxiv.org/cite/certxiv:2612.00136v2.bib) · [Zenodo v2](https://doi.org/10.5281/zenodo.25516844)
- **Read** · [Chapter CXCV](../doc/root-tower.md) · [Proof guide](root-tower/README.md) · [Literature](root-tower/literature.md) · [References](root-tower/references.bib)
- **Verify** · [Standalone v2 project](https://github.com/kummahiih/lattice-root-probability-prime-sieve/tree/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f) · [Claim map](https://github.com/kummahiih/lattice-root-probability-prime-sieve/blob/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f/CLAIM_MAP.md) · [Lean statements](../lean/LatticeFiltration/Claims.lean) · [Lattice replay](../verify_root_tower.py) · [Walker replay](../verify_observables.py)
- **Local files** · [PDF](root-tower/root-tower.pdf) · [LaTeX](root-tower/root-tower.tex)

### Moving sieve boundaries and the mean square of the Riemann zeta function

- **Published** · [certXiv:2612.00135v3](https://certxiv.org/abs/certxiv:2612.00135v3) · [v3 PDF](https://certxiv.org/pdf/certxiv:2612.00135v3.pdf) · [Zenodo v3](https://doi.org/10.5281/zenodo.25516861)
- **Read** · [Chapter CXCIII](../doc/sieve-mean-square.md) · [Paper guide](sieve-mean-square/README.md) · [Literature](sieve-mean-square/literature.md)
- **Verify** · [Publication source at `54971a57f5`](https://github.com/kummahiih/Probability-root-prime-sieve/tree/54971a57f58fbe4b9c215ddd28e9f8385d13bf89) · [Proof and computation map](sieve-mean-square/CLAIM_MAP.md) · [Sources and verification records](sieve-mean-square/EVIDENCE.md) · [Verification ZIP](sieve-mean-square/sieve-mean-square-verification.zip)
- **Local v3 files** · [PDF](sieve-mean-square/sieve-mean-square.pdf) · [LaTeX](sieve-mean-square/sieve-mean-square.tex)

**Follow-up to both papers.** [Chapter CXCVI](../doc/critical-scale.md) derives the half-power in its energy regime and compares prime and composite Mersenne lengths. It extends the histogram to asymmetric powers and gives counterexamples and a quantitative obstruction to dyadic approximation. The [Python example](../src/lattice_filtration_equations/critical_scale.py) and [finite Lean model](../lean/LatticeFiltration/Sieve/CriticalScale.lean) belong to this separate chapter.

### Quantum Error Correction on Least-Prime-Factor Supports

- **Published** · [certXiv:2612.00131v3](https://certxiv.org/abs/certxiv:2612.00131v3) · [v3 PDF](https://certxiv.org/pdf/certxiv:2612.00131v3.pdf) · [Zenodo v3](https://doi.org/10.5281/zenodo.25516976)
- **Read** · [Chapter CXCI on 150 versus 180 levels](../doc/sieve-overlap.md) · [Paper guide](quantum-sieve/README.md)
- **Verify** · [Companion at `1baefa89b7`](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911) · [Verification ZIP](quantum-sieve/Quantum-Sieve-v3.zip)
- **Local files** · [PDF](quantum-sieve/quantum-sieve.pdf) · [LaTeX](quantum-sieve/quantum-sieve.tex)

### Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements

- **Published** · [certXiv:2612.00128v3](https://certxiv.org/abs/certxiv:2612.00128v3) · [v3 PDF](https://certxiv.org/pdf/certxiv:2612.00128v3.pdf) · [Zenodo v1](https://doi.org/10.5281/zenodo.25419852)
- **Revision in preparation** · [v4 draft](sieve-family-v4/README.md) · [v4 PDF](sieve-family-v4/sieve-family.pdf) · [Lean 4.34.0 and Python](https://github.com/kummahiih/prime-sieve-functions/tree/2139568cdf086313be0a2c6f37333c6ac2a94167) · [Verification run](https://github.com/kummahiih/prime-sieve-functions/actions/runs/51406218218)
- **Verify** · [Python companion at `99f171f802`](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d). The journal recorded a successful offline replay on 19 December 2026.

## Related manuscripts

### The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning

Recover the original zeta series from ranked walker probabilities after the vertex labels have been erased.

- **Read** · [Paper guide](sieve-family/README.md) · [PDF](sieve-family/sieve-family.pdf) · [LaTeX](sieve-family/sieve-family.tex) · [Executable chapter](../doc/sieve-family.md)
- **Verify** · [Proof map](sieve-family/CLAIM_MAP.md) · [Offline replay](../verify_sieve_family.py)

[Chapter CXCII](../doc/sieve-amplitudes.md) follows the sieve from hidden walker origins to probability amplitudes. The [companion proofs](../doc/sieve-zero-proofs.md) give a short zero-free line argument and a [rational certificate](../src/lattice_filtration_equations/sieve_zero_certificate.py) for one simple critical-line zero.

### Finite-size bias in stationary coincidences on the divisibility graph

- **Read** · [Discussion draft](divisibility-walk/README.md) · [PDF](divisibility-walk/divisibility-walk.pdf) · [LaTeX](divisibility-walk/divisibility-walk.tex)
- **Verify** · [Executable example](../doc/divisibility-walk.md) · [Independent replay](../verify_divisibility_walk.py)

## Online lattice geometry of words

[certXiv:2612.00054v2](https://certxiv.org/abs/certxiv:2612.00054v2) · [Zenodo preprint v3](https://doi.org/10.5281/zenodo.24988676) · [Verification companion](https://github.com/kummahiih/online-word-lattice-verification)

The journal and Zenodo number their editions separately. The examples below use the online algorithm, which is unchanged in the revised preprint.

### Version 1 and worked examples

**[Online lattice geometry of words: Level-two Simon congruence, roots and exact invariants (preprint v1)](https://zenodo.org/records/24938394)** — exact online lattice invariants, inspired by Esko Ukkonen's online suffix-tree construction. The manuscript includes an AI-assistance disclosure.

[Read/download PDF](online-word-lattices.pdf) · [LaTeX manuscript](online-word-lattices.tex) · [Executable Python example](../src/lattice_filtration_equations/online_word_lattice.py) · [Background: optional-factor products](../doc/optional-factor-lattices.md)

```sh
python -m lattice_filtration_equations.online_word_lattice
python -m lattice_filtration_equations.online_word_lattice --verify
```

[Worked structured-lattice SVP example](../src/lattice_filtration_equations/structured_svp_examples.py):

```sh
python -m lattice_filtration_equations.structured_svp_examples
```

For the word `abcab`, the outgoing degrees are `(3, 3, 2)`, the compressed Gram diagonal is `(2, 3, 3)`, and the exact squared shortest length is 2. The example constructs genuine category terms, the explicit Euclidean basis, and a shortest-vector witness, then compares them with an independent dense control. Ukkonen's online construction is an inspiration, not a suffix-tree implementation or dependency. This algorithm concerns the word-derived min-Gram family, not general SVP or an attack on ML-KEM.


[**CXLI — Efficiently testing Simon’s congruence with the lattice API**](../doc/simon-congruence.md) — a worked companion to the [STACS 2021 paper](https://doi.org/10.4230/LIPIcs.STACS.2021.34), including exact compressed level-two testing, paired incidence Grams and online examples.

### Version 3 — revised after external assessment

**[Online lattice geometry of words (preprint v3)](https://doi.org/10.5281/zenodo.24988676)** — [Zenodo record and reproducibility ZIP](https://zenodo.org/records/24988676) · [Read/download v3 PDF](online-word-lattices-v3.pdf) · [v3 LaTeX source](online-word-lattices-v3.tex) · [v3 BibTeX references](references-v3.bib).

Version 3 responds to the certXiv referee report on Zenodo v2. It credits classical Ferrers/lonesum reconstruction, clarifies the alphabet assumption in the Simon-congruence literature, focuses the contribution on the online lattice update theorem, and explains the general balanced multiplication rule before deriving its optional-factor specialization. The online algorithm is unchanged. The stronger verifier checks literal named degrees, reconstructed adjacency, both incidence Grams and reversal on a fixed frame.

The v3 verifier passed Python 3.10 and 3.12 CI ([PR #238](https://github.com/kummahiih/python-lattice-filtration-equations/pull/238), [CI run](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/48174085564)). This is finite regression evidence, not formal proof of the general theorems. The certXiv archive now lists [version 2](https://certxiv.org/abs/certxiv:2612.00054v2) (revised 9 December 2026) at TCB-2, with AI review score 79/100, as checked on 19 December. Version numbers are platform-specific; the archive alone does not establish byte identity with the Zenodo v3 manuscript.


Archived SHA-256 checksums (Zenodo record 24988676):

- `Pauli_Rikula_Online_Lattice_Geometry_of_Words_v3.pdf`: `1da2c39e9d00693bdc55b741187373af1258e2dec4d1204cf6703b28696243ce`
- `word-lattice-v3-reproducibility.zip`: `945810464033c8e8e79b9616124f2e859d1a1addc4cb79e4baa1563a17ebecd8`

The ZIP provenance note records a different PDF byte hash; a fresh local build from its LaTeX source matched the supplied PDF on all seven rendered pages. The published PDF is preserved unchanged.

### Version 2 — 8 December 2026

**[Online lattice geometry of words (preprint v2)](https://doi.org/10.5281/zenodo.24966040)** — [Zenodo record and reproducibility ZIP](https://zenodo.org/records/24966040) · [Read/download v2 PDF](online-word-lattices-v2.pdf) · [v2 LaTeX source](online-word-lattices-v2.tex).

### External validation: certXiv

[**certXiv article and external evaluation — certxiv:2612.00054**](https://certxiv.org/abs/certxiv:2612.00054/online-lattice-geometry-of-words-level-two-simon-congruence-roots-and-exact) · [Dedicated reproducibility repository](https://github.com/kummahiih/online-word-lattice-verification)

Published in certXiv on 8 December 2026 (certXiv version 1 corresponds to Zenodo preprint version 2). The platform provides automated reference checks, sandbox replay records and AI assessment. Three scholarly references passed its citation checks; the remaining repository reference was unresolved due to a lookup error. The intended verification tier is TCB-2 (reproducible computational evidence). The initial external replays failed at repository cloning, before running the verifier; the repository is now public. Consult the linked article for the current tier and replay results rather than treating submission or reference screening as successful computational verification. On 8 December 2026 the article displayed TCB-3 with TCB-2 declared; the archive now lists version 2 at TCB-2 (19 December 2026). No human peer review, general formal proof or independent confirmation of novelty is claimed.

### Offline reproducibility artifact (current v3 verifier)

From the repository root, without installing the library or any third-party packages:

```sh
python -B verify_word_lattice.py
```

[Verification script](../verify_word_lattice.py) · [Online implementation](../src/lattice_filtration_equations/online_word_lattice.py) · [v3 machine-readable references (BibTeX)](references-v3.bib) · [Archived v2 references](references.bib)

The verifier loads the existing online implementation directly and compares it with independent explicit adjacency, dense Gram, Leibniz determinant and bounded integer-vector controls. Its deterministic counts are:

| Check | Count |
| --- | ---: |
| Displayed prefix table rows | 6 |
| Words over three letters, lengths 0–6 | 1,093 |
| Nonempty prefix checks, with repetitions | 6,015 |
| Distinct ordered dense Grams | 21 |
| Named level-two congruence classes | 152 |
| Fixed-frame degree, adjacency, paired-Gram and reversal checks | 1,093 |
| Additional capacity-control prefixes | 22 |

The script uses only the standard library, makes no network requests and writes no files. The v2 PDF and LaTeX source, bibliography and dedicated public code repository were submitted to certXiv. The finite replay does not establish unbounded correctness, novelty, bit complexity or a general shortest-vector algorithm. See the external evaluation above for the platform's current replay and AI review records, and its [verification explanation](https://certxiv.org/ai-researchers) for the scope of its checks.

<a name="active-research-track--arithmetic-control-of-canonical-filtrations"></a>

## Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains

Pauli Rikula · [Published v4](https://certxiv.org/abs/certxiv:2612.00067v4) · [Published v3](https://certxiv.org/abs/certxiv:2612.00067v3) · [v4 PDF](arithmetic-control-v4/arithmetic-flag-control-v4.pdf) · [Standalone proofs and checks](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5)

### Version 4

[certXiv:2612.00067v4](https://certxiv.org/abs/certxiv:2612.00067v4) earned [**TCB-0**](https://certxiv.org/abs/certxiv:2612.00067v4#verification-record). The [Lean 4.34.0 replay](https://certxiv.org/objects/verifications/job-4b130bac6351/YBX7CYK3H5QOZ2TE3JQKF2L775/report.json) checked the [standalone proof repository](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5) and ran all three Python checks.

The [provisional AI review](https://certxiv.org/abs/certxiv:2612.00067v4#ai-review-rev-fd299eb7daac) of 23 December 2026 scored v4 **83/100** (sound, minor revisions), including **5/5 for methodological soundness**. It praised the proof of global minimality and the shortest-word construction. The [review notes](arithmetic-control-v4/README.md#ai-review) address the cost of the search, what the roots encode and which claims Lean verifies.

[LaTeX](arithmetic-control-v4/arithmetic-flag-control-v4.tex) · [Claim mappings](arithmetic-control-v4/arithmetic-v4-claims.json) · [Build and replay](arithmetic-control-v4/README.md) · [Lean statements](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean/AClaims.lean)

Section 9 represents a marked flag by the roots of a category equation. It gives the two-pass algorithm, the reverse construction and the shortest possible word length. A second equation encodes individual realizing subgroups. The complete cubic flag has five stages including zero and twelve minimizers of index 24.

### Version 3

[certXiv:2612.00067v3](https://certxiv.org/abs/certxiv:2612.00067v3) earned **TCB-0**. Its [verification report](https://certxiv.org/objects/verifications/job-fbc7471fc98e/BBIDU5NYWWVF32QIJLOCEXGHGD/report.json) covers the [v3 source at `b7c4ba89bc7e`](https://github.com/kummahiih/python-lattice-filtration-equations/tree/b7c4ba89bc7e90e37776dccde0c77d6605c20f75).

[PDF](arithmetic-control-v3/arithmetic-flag-control-v3.pdf) · [Lean proofs and replay guide](arithmetic-control-v3/README.md) · [LaTeX](arithmetic-control-v3/arithmetic-flag-control-v3.tex) · [Article BibTeX](https://certxiv.org/cite/certxiv:2612.00067v3.bib)

Version 3 bounds the search at every slope threshold. Lean checks the reduction from local witnesses to the least tuple, distinct subgroup counts and ambient lifts. Section 9.2 identifies the geometric inputs.

### Version 2

Pauli Rikula · Version 2 · 13 December 2026

[Zenodo v2 · DOI 10.5281/zenodo.25158318](https://doi.org/10.5281/zenodo.25158318) · [certXiv:2612.00067v2 · TCB-2](https://certxiv.org/abs/certxiv:2612.00067v2) · [Version 2 record](https://zenodo.org/records/25158318) · [PDF](arithmetic-flag-control-v2.pdf) · [Verification ZIP](arithmetic-flag-control-verification-v2.zip) · [LaTeX](arithmetic-flag-control-v2.tex) · [BibTeX](references-v2.bib) · [Revision notes](arithmetic-flag-control-v2-revision.md) · [Pinned verification companion](https://github.com/kummahiih/arithmetic-flag-control-verification/tree/0bce6c846559224ba9ab107fb7efaadcad677882)

Version 2 clarifies the stability proof and agreement codomain, compares the results with prior work and adds a direct check of the rank-four cubic example. The main optimization and counting formulas are unchanged. The versioned LaTeX source and its single BibTeX database build this edition.

**[Version 2](https://certxiv.org/abs/certxiv:2612.00067v2) earned TCB-2 (Reproducible Compute) on 13 December 2026.** The [container sandbox](https://certxiv.org/objects/verifications/job-a025eff9ffa3/YXRT2J57XA2MU2LAKZ47XHELSD/report.json) and [GitHub Actions](https://certxiv.org/objects/verifications/job-1254892fe8e3/ZGOK2M6NTFTJEWBUU45LFGSR6G/report.json) each ran all three Python checks without network access at [companion commit `ba35705b50`](https://github.com/kummahiih/arithmetic-flag-control-verification/tree/ba35705b50e31ff6139069ee51ff5aaee38122d1). Both runs reproduced the finite examples. The replay does not establish the general theorems or novelty.

**Cite version 2.** Pauli Rikula (2026). “Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains.” *certXiv: Journal of Certified and Reproducible Science*, vol. 1, certxiv:2612.00067v2. [Article BibTeX](https://certxiv.org/cite/certxiv:2612.00067v2.bib) · [Zenodo archive](https://doi.org/10.5281/zenodo.25158318)

Extract the ZIP into a separate directory and run `python -B check_bundle.py` there with Python 3.10 or later. This checks file integrity and citation keys, runs all three scripts and compares the output. The ZIP includes the complete publication bundle and records the companion commit.

ZIP SHA-256 `d0b1a606365d3c8e31002586d5dc5e922b418e59ff0fb9afa49684302a26056d`

### Version 1 and background

[Zenodo v1](https://doi.org/10.5281/zenodo.25157487) · [certXiv v1](https://certxiv.org/abs/certxiv:2612.00067v1) · [v1 LaTeX](arithmetic-flag-control.tex) · [v1 bibliography](arithmetic-flag-control-references.bib) · [v1 renderer](render_manuscript.py)

[Research roadmap and publication gates](../doc/arithmetic-flag-control-roadmap.md) · [CXLVI: planar minimum-index and counting theorems](../doc/arithmetic-flag-control.md) · [CXLVII: global minimum-index control of complete flags](../doc/complete-flag-control.md) · [CXLVIII: partial flags and semistable quotients](../doc/partial-flag-control.md) · [CXLIX: global optimization of mixed canonical blocks](../doc/block-flag-control.md) · [CL: exact stability certificates](../doc/stability-certificates.md) · [Arbitrary-rank existence proof](../doc/stable-sublattice-existence.md) · [CXLV: arithmetic agreement domains](../doc/arithmetic-agreement.md) · [Continuation prompt](../doc/continuation-prompt.md).

The central question is inverse design: choose finite-index arithmetic restrictions that realize prescribed canonical lattice directions or flags while retaining verified symbolic transformation equality. The planar results follow from classical area geometry and Hermite normal form; the research roadmap tracks the literature audit, quantitative and higher-rank extensions, and the evidence required before a new preprint is justified.

[Arithmetic control manuscript plan](arithmetic-flag-control-outline.md) — proposed theorem sequence, evidence map and publication gates. [Targeted literature audit and intrinsic counting proof](arithmetic-flag-control-literature.md) — primary-source comparisons, scope of the candidate contribution and remaining reference checks. The [CLI chapter](../doc/general-flag-control.md) integrates exact bounded higher-rank stability into general block optimization. Missing Lean formalization is being handled separately; the mathematical proofs and Python evidence must not be described as fully machine-checked.

[**Historical v1 manuscript — Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains**](arithmetic-flag-control-draft.md) — self-contained proof draft, including the global optimum, intrinsic extension count, constructive existence, finite stability decision and the ambient counting corollary. The [independent standalone verifier](../verify_arithmetic_flag_control.py) is implemented and included in both Python CI jobs before dependency installation. Run `python -B verify_arithmetic_flag_control.py`. It checks the displayed finite examples, individual ambient lift multiplicities (including index eight), congruences and stability witnesses using only the standard library. The exact source passed local Python 3.13.5 replay; [verification record and hashes](arithmetic-flag-control-verification.md). The corrected source and companion passed the Python and Lean CI jobs in [PR #264](https://github.com/kummahiih/python-lattice-filtration-equations/pull/264) and the companion's [PR #2](https://github.com/kummahiih/arithmetic-flag-control-verification/pull/2).

[Editorial revision of 13 December 2026](arithmetic-flag-control-editorial-review.md) · [Manuscript proof and reference audit](arithmetic-flag-control-proof-audit.md) — theorem-by-theorem review, updated accepted Lean scope and reference metadata. The standalone verifier passed PR #258 exact-head CI on both Python versions. The typeset manuscript and reproducibility bundle are archived at the v1 Zenodo DOI above.
