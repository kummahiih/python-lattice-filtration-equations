# Version 2 revision notes

Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains  
Pauli Rikula · 13 December 2026

The main optimization theorem, counting formulas and numerical tables are unchanged. This revision responds to the automated assessment of [certXiv v1](https://certxiv.org/abs/certxiv:2612.00067v1).

## Mathematical clarifications

- Theorem 4.2 now fixes a positive rank strictly below the ambient rank in the determinant comparison. Taking the subgroup equal to the full lattice gives ratio one. Rank one needs no such comparison.
- Section 8.2 specifies the free abelian target of the two maps.
- Theorem 5.1 explains why the least choice is safe even when the next block's admissible indices have gaps. Lowering the previous index weakens the next slope threshold.

## Changes in response to the review

1. A single BibTeX database supplies all 11 references. Each cited work has one descriptive key. The LaTeX source contains no parallel numbered bibliography.
2. Section 9.1 uses the equidistribution statement in the abstract of [Goldstein and Mayer](https://doi.org/10.1515/form.2003.009). Translating the index-q family to a fixed block and taking a continuity ball inside the strictly stable region gives existence for all sufficiently large indices. This qualitative argument leaves the first admissible index and exact counts undetermined. The constructive proof is independent of equidistribution.
3. Section 1 gives the exact intersection condition and determinant attained in [Forst and Fukshansky, Theorem 1.1, author preprint p. 2](https://www1.cmc.edu/pages/faculty/lenny/papers/lattice_extensions.pdf#page=2). The saturation argument explaining minimality is included in the text.
4. Sections 6 and 9 distinguish the pinned research optimizer, selected Lean results, the mathematical proofs and the finite scripts supplied here.
5. Section 9.2 identifies the fixtures. The new cubic check exhausts strictly increasing diagonals through index 24 and checks all 12 minimizing Hermite normal forms via the projected metrics.

The local build and finite checks do not imply external replay, independent peer review or formal verification of the full results.
