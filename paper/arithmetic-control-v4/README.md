# Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains

Pauli Rikula · Revision 4 · 23 December 2026

[PDF](arithmetic-flag-control-v4.pdf) · [LaTeX](arithmetic-flag-control-v4.tex) · [Bibliography](references.bib) · [Published v3](https://certxiv.org/abs/certxiv:2612.00067v3) · [Standalone verification](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5)

## What changed

Section 9 develops the category equation from the port and arrow operations. It gives the chain test for an arbitrary graph, a two-pass algorithm for a word, the shortest encoding of a marked flag and an inverse from root selections to subgroup matrices. The word `abcad` illustrates why a cut at position four can represent a stage of rank three.

Sections 2, 6 and 7 clarify rank notation, the inverse compound matrix and the ambient theorem for any saturated subgroup of positive rank. Section 10 separates arithmetic proofs, Euclidean hypotheses, fixed computations and the use of equidistribution for a specific Smith type. All bibliography entries point to published work.

## Verification target

Use [kummahiih/arithmetic-flag-control-lean](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5) at commit `d8b218869bb19c357bb43aade12db5f62ae6e9b5` for this revision. It has a root Lake project, [named claims](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean/AClaims.lean), an [axiom audit](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/checks/Audit.lean) and [three standard-library checks](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/certxiv.json). Its README maps the paper to proof files.

```sh
git clone https://github.com/kummahiih/arithmetic-flag-control-lean.git
cd arithmetic-flag-control-lean
git checkout --detach d8b218869bb19c357bb43aade12db5f62ae6e9b5
sh replay.sh
```

Lean 4.34.0 verifies the arithmetic solver given the stated block data and the two directions of the word construction. It also checks the independent digit representation and the reader for a positive enumerated family. The paper proves the geometric inputs, the lower bound on word length and the mixed-radix interpretation of Hermite columns. Python checks finite instances independently.

The [claim mappings](arithmetic-v4-claims.json) contain 41 source quotations and their dependencies. Nineteen entries name Lean declarations, including the conditional minor bound in [RootRowSum](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean/RootRowSum.lean). A declaration name identifies a formal statement and its explicit hypotheses. It makes no claim about external ingestion or certification.

The [v3 TCB-0 report](https://certxiv.org/objects/verifications/job-fbc7471fc98e/BBIDU5NYWWVF32QIJLOCEXGHGD/report.json) belongs to [the v3 commit](https://github.com/kummahiih/python-lattice-filtration-equations/tree/b7c4ba89bc7e90e37776dccde0c77d6605c20f75). Revision 4 uses a separate verification repository.

## Build the paper

From this directory, use pdfLaTeX and BibTeX.

```sh
pdflatex -halt-on-error arithmetic-flag-control-v4.tex
bibtex arithmetic-flag-control-v4
pdflatex -halt-on-error arithmetic-flag-control-v4.tex
pdflatex -halt-on-error arithmetic-flag-control-v4.tex
```

Run `python check_claims.py` here to check each quotation, citation key and dependency. Pass a local checkout of the verification repository as the optional argument to check the pinned revision and the correspondence with audited declaration names.
