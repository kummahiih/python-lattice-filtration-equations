# Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements

Pauli Rikula · Version 4 draft · 23 December 2026

[PDF](sieve-family.pdf) · [LaTeX](sieve-family.tex) · [Bibliography](references.bib) · [Published v3](https://certxiv.org/abs/certxiv:2612.00128v3) · [Response to the v3 review](https://github.com/kummahiih/prime-sieve-functions/blob/2139568cdf086313be0a2c6f37333c6ac2a94167/v4-review.md)

When 5 acts, the weight at 5 stays fixed and the next ranked weight drops. This one-step comparison recovers a finite stage $r$ from exactly $r+2$ leading ratios. With fixed slots and sufficiently small relative error, each substitution costs two additional entries and each marked erasure costs one.

With independent samples, the observer counts distinct locations within each batch. The proof compares this procedure with a lower bound allowing all arithmetic labels. Appendix E gives the uniform bound across stages. Appendix F works out the finite instance on 1,000 vertices.

## Verification

The [companion project](https://github.com/kummahiih/prime-sieve-functions/tree/2139568cdf086313be0a2c6f37333c6ac2a94167) pins the Lean 4.34.0 sources, tests, verifier and evidence. The [automated checks](https://github.com/kummahiih/prime-sieve-functions/actions/runs/51406218218) run Lean and Python separately. The journal assigns its own verification tier after replay. The linked v3 record covers the earlier Python verifier.

- [Formal statements and assumptions](https://github.com/kummahiih/prime-sieve-functions/blob/2139568cdf086313be0a2c6f37333c6ac2a94167/CLAIM_MAP.md) cover the prefix threshold, the obstruction at full pruning, the scaled tolerance, and the finite risk inequality under their stated hypotheses.
- [Evidence index](https://github.com/kummahiih/prime-sieve-functions/blob/2139568cdf086313be0a2c6f37333c6ac2a94167/evidence/index.json) maps 55 passages to source lines and PDF pages. Of these, 25 name a Lean theorem directly. The graph limits, statistical rate and finite concentration estimate have written proofs.
- [Proof queries](https://github.com/kummahiih/prime-sieve-functions/blob/2139568cdf086313be0a2c6f37333c6ac2a94167/evidence/Declarations.lean) and [recorded signatures](https://github.com/kummahiih/prime-sieve-functions/blob/2139568cdf086313be0a2c6f37333c6ac2a94167/evidence/declarations.json) identify the hypotheses and axiom dependencies of 63 theorems.
- [Reference notes](https://github.com/kummahiih/prime-sieve-functions/blob/2139568cdf086313be0a2c6f37333c6ac2a94167/evidence/SOURCES.md) give precise locators and explain the comparison with occupancy and binary testing.

## Building the paper

Run these commands in this directory with pdfLaTeX, Palatino, Latin Modern and PGFPlots installed. The source embeds its bibliography and figure.

```bash
pdflatex -interaction=nonstopmode -halt-on-error sieve-family.tex
pdflatex -interaction=nonstopmode -halt-on-error sieve-family.tex
```

For the Lean and Python checks, use the commands in the [pinned companion README](https://github.com/kummahiih/prime-sieve-functions/blob/2139568cdf086313be0a2c6f37333c6ac2a94167/README.md).
