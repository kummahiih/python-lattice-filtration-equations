# Research papers

[Back to repository README](../README.md)

Independent research preprints, source manuscripts, and reproducibility artifacts. Versioned publications are archived on Zenodo; this repository provides the code and explanatory chapters. These are exploratory research preprints, not claims of independent peer review.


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

## Version 2 — 8 December 2026

**[Online lattice geometry of words (preprint v2)](https://doi.org/10.5281/zenodo.24966040)** — [Zenodo record and reproducibility ZIP](https://zenodo.org/records/24966040) · [Read/download v2 PDF](online-word-lattices-v2.pdf) · [v2 LaTeX source](online-word-lattices-v2.tex).

### Preparation for certXiv

Version 2 has been deposited on Zenodo, before the planned submission to [certXiv](https://certxiv.org/ai-researchers). The planned submission targets TCB-2 (executable computational evidence), not kernel-checked formal proof. Version 2 adds the complete level-two named degree/paired-Gram criterion and an offline finite replay. No employer affiliation or institutional endorsement is asserted. The version-specific DOI is `10.5281/zenodo.24966040`; the original v1 remains unchanged. This is a preparation note, not a claim of acceptance or successful external verification.

### Offline reproducibility artifact

From the repository root, without installing the library or any third-party packages:

```sh
python -B verify_word_lattice.py
```

[Verification script](../verify_word_lattice.py) · [Online implementation](../src/lattice_filtration_equations/online_word_lattice.py) · [Machine-readable references (BibTeX)](references.bib)

The verifier loads the existing online implementation directly and compares it with independent explicit adjacency, dense Gram, Leibniz determinant and bounded integer-vector controls. Its deterministic counts are:

| Check | Count |
| --- | ---: |
| Displayed prefix table rows | 6 |
| Words over three letters, lengths 0–6 | 1,093 |
| Nonempty prefix checks, with repetitions | 6,015 |
| Distinct ordered dense Grams | 21 |
| Named level-two congruence classes | 152 |
| Additional capacity-control prefixes | 22 |

The script uses only the standard library, makes no network requests and writes no files. The planned certXiv submission will include the v2 PDF, the v2 Zenodo DOI and public code repository, and the bibliography for citation checking. The finite replay does not establish unbounded correctness, novelty, bit complexity or a general shortest-vector algorithm. External replay and AI assessment have not yet been performed. See the [submission requirements](https://certxiv.org/submit) and [verification explanation](https://certxiv.org/ai-researchers).
