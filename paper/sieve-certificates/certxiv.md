# certXiv working notes

**Submission on hold.** This is a research draft for review. The evidence link pins the verifier revision associated with this draft. Confirm the selected repository revision before any future submission.

[Manuscript source](sieve-certificates.tex) · [Matching PDF](sieve-certificates.pdf) · [References](references.bib) · [Submission form](https://certxiv.org/submit)

## Title

Sharp Bounds for Majority Obstructions in Prime-Divisor Assignment Fibres

**Subtitle** — Checksums and error detection with category equations

## Author

Pauli Rikula

## Abstract

How many trusted bits must accompany a record if one ordinary category equation must check the received bits? For c independent binary choices we prove that the exact cost of detecting every nonzero error of weight below d and every burst of span at most B is max(B, c − floor(c/d)). The bound permits nonlinear encoders. It follows from a packing theorem for arbitrary downward-closed error families. We construct the equation on the original bits and give a linear-time checksum and erasure decoder. For prime-divisor assignments we derive an exact cost in the incidence metric, with switch weights four and six. We also classify when rejecting the untagged fibre can require five varying children. The cutoffs are 169 through 174 and all integers from 289 onwards. The minimum width can resolve a tied inverse observation.

## Plain-language summary

A reader keeps a reliable checksum and receives a possibly damaged record. How many checksum bits are needed if one category equation must verify the record? We give an exact rule, explain when a simpler checksum uses less space, and show how the rule applies to choices of prime divisors. We also determine when the untagged records themselves fail the equation test and use the smallest failure to resolve an ambiguous observation.

## Suggested indexing

**Main subject** — Mathematics, combinatorics

**Keywords** — checksums, error detection, category equations, majority closure, prime divisors, labelled assignments, inverse problems, Lean 4

## Evidence

**Repository URL** — https://github.com/kummahiih/exact-cutoff-classification

**Checked source** — [ce528c4939](https://github.com/kummahiih/exact-cutoff-classification/tree/ce528c49393a412f086faf1d2f3b515d956cfae8)

**Formal proof target** — Lean 4 (TCB-0). Both Cutoff.lean and Checksum.lean build by default. The two Python audits are supplemental. Journal replay and tier assignment are separate from repository CI.

**Tools used** — ChatGPT, Codex, Lean 4, Python

**Scope** — AI assistance was used for the manuscript, mathematical arguments and code. Lean checks the linked-coordinate and weighted difference results, finite tables, invariance under fixed columns, the arithmetic characterization with an explicit prime-interval hypothesis, the stopping rule and the exact inverse at arrival 19. The full redundancy and classification theorems remain partly on paper. Section 20 maps the checked results to the mathematical claims.

## Claim locations

The offsets use the exact UTF-8 source in this revision, starting at zero and excluding the final byte position. Recalculate them after editing the source or changing line endings.

| Claim | Byte range | Evidence and assumptions |
| --- | --- | --- |
| Packing bound | 8306–8730 | Section 3. Lean proves realization of the linked columns. Counting and construction are written proofs. |
| Distance and span | 14313–14654 | Section 5. The proof uses the packing bound and interleaving. The finite audit covers lengths up to eight. |
| Exact classification | 18715–19132 | Sections 7–11. The graph reduction is written. Lean checks the arithmetic criterion assuming the interval theorem, plus the local cases. |
| Anchored upper bound | 25734–25991 | Sections 7–8. The input includes a feasible assignment. The graph proof is written. |
| Two switch sizes | 39163–39640 | Sections 12–13. A written packing proof and an independent dynamic program on a finite grid. |
| Unbounded sieve construction | 41926–42300 | Section 14. The proof uses Bertrand’s postulate. One million is a worked cutoff. |
| Joint inverse | 45545–45909 | Section 15. The record supplies a minimum of five. Lean checks propagation of the stopping test. |
| Recovery at arrival 19 | 46998–47267 | Section 16. Lean proves the inverse and the arithmetic filter. The link to the fibre minimum uses Theorem 4. |

Only the author can confirm personal review, the author agreement, licence and submission details. No publication identifier or journal verification status is assumed.
