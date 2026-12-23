# certXiv submission notes

[Manuscript source](sieve-certificates.tex) · [Matching PDF](sieve-certificates.pdf) · [References](references.bib) · [Submission form](https://certxiv.org/submit)

## Title

Sharp Bounds for Majority Obstructions in Prime-Divisor Assignment Fibres

## Author

Pauli Rikula

## Abstract

For each composite up to an integer cutoff N, choose one prime divisor at most the square root of N. Fix the number of composites assigned to each prime. If a bitwise majority of three such assignments can violate these constraints, how few composites need to vary? We prove that some feasible choice of totals requires exactly five varying composites if and only if N is between 169 and 174 inclusive or N is at least 289. At every other cutoff, four suffice whenever a violation exists. The gap begins when 35 and 175 share the eligible pair 5 and 7. Exploiting this repetition can require changing the starting assignment. With any prescribed starting assignment, five always suffice. A labelled directed graph yields a witness in linear time given the incidences and a feasible assignment. We also invert a tied rational observation. At arrival 19 the root 1/364 permits exactly 169 and 268. A recorded minimum of five selects 169, even when the incidence length is lost.

## Plain-language summary

Each composite number chooses one of its small prime divisors. Three assignments can agree on how many numbers each prime receives, yet a majority vote can break those totals. We determine exactly when showing this can require five changing choices, and use that minimum to recover a missing cutoff from a rational observation.

## Suggested indexing

**Main subject** — Mathematics, combinatorics

**Keywords** — majority closure, prime divisors, labelled assignments, semicomplete digraphs, tournament scores, inverse problems, Lean 4

## Evidence

**Repository URL** — https://github.com/kummahiih/exact-cutoff-classification

**Checked source** — [0e25329838](https://github.com/kummahiih/exact-cutoff-classification/tree/0e253298386c4f11497496e607899ceb90185b63)

**Formal proof target** — Lean 4 (TCB-0). The default Lake target builds all declarations in `Cutoff.lean`. The finite checks in `verify.py` are supplemental. Journal replay and tier assignment are separate from repository CI.

**Tools used** — ChatGPT, Codex, Lean 4, Python

**Scope for the research notes** — AI assistance was used for the manuscript, mathematical arguments and code. Lean checks the finite tables, invariance under fixed columns, the arithmetic characterization with an explicit prime-interval hypothesis, the stopping rule and the exact inverse at arrival 19. The reduction from general assignment fibres to the local tables and the probability model are proved in prose. The independent Python implementation recomputes finite examples. These checks do not formalize the whole classification theorem.

## Claim locations

The offsets use the exact UTF-8 source in this revision, starting at zero and excluding the final byte position. Recalculate them after editing the source or changing line endings.

| Claim | Byte range | Evidence and assumptions |
| --- | --- | --- |
| Exact classification | 4525–4942 | Sections 2–6. The proof uses the fourth Ramanujan prime and the graph reduction. Lean checks the arithmetic criterion and local cases. |
| Anchored upper bound | 11296–11553 | Sections 2–3. The input includes a feasible assignment. The graph proof is written. |
| Joint inverse | 22711–23075 | Section 7. The record supplies a minimum of five. Lean checks the propagation of the stopping test. |
| Recovery at arrival 19 | 24164–24433 | Section 8. Lean proves the complete inverse and the arithmetic filter. The link to the fibre minimum uses Theorem 1. |

Only the author can confirm personal review, the author agreement, licence and submission details. No publication identifier or journal verification status is assumed.
