# Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains

Pauli Rikula · Revision 4 · 23 December 2026

[Published v4](https://certxiv.org/abs/certxiv:2612.00067v4) · [PDF](arithmetic-flag-control-v4.pdf) · [LaTeX](arithmetic-flag-control-v4.tex) · [Bibliography](references.bib) · [Published v3](https://certxiv.org/abs/certxiv:2612.00067v3) · [Standalone verification](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5)

## What changed

Section 9 develops the category equation from the port and arrow operations. It gives the chain test for an arbitrary graph, a two-pass algorithm for a word, the shortest encoding of a marked flag and an inverse from root selections to subgroup matrices. The word `abcad` illustrates why a cut at position four can represent a stage of rank three.

Sections 2, 6 and 7 clarify rank notation, the inverse compound matrix and the ambient theorem for any saturated subgroup of positive rank. Section 10 separates arithmetic proofs, Euclidean hypotheses, fixed computations and the use of equidistribution for a specific Smith type. All bibliography entries point to published work.

## AI review

The [23 December 2026 AI report](https://certxiv.org/abs/certxiv:2612.00067v4#ai-review-rev-fd299eb7daac) scored v4 **83/100** (sound, minor revisions), up from [74/100 for v3](https://certxiv.org/abs/certxiv:2612.00067v3#ai-review-rev-c687a172d67f). certXiv marked this as a provisional backup review while the primary review was queued. The [live review](https://certxiv.org/abs/certxiv:2612.00067v4#ai-review) shows the current assessment.

The referee gave **5/5 for methodological soundness**. It highlighted the constructive stability witness, the proof that every minimizer has the same index tuple even when local counts have gaps, and the matching upper and lower bounds on word length.

Three points help interpret the referee's concerns.

- **Search cost.** The bound in §4 makes the search finite. In §6 the number of exterior coordinates grows rapidly with rank, and most candidates can fail the decomposability test. These bounds give a decision procedure with no claim of practical efficiency in high ranks.
- **What the roots encode.** Section 9 uses the nonstandard term “category equation” for an equation built from ports and arrows. Its flat roots are sets closed under prerequisites, also called order ideals of the reachability preorder. The word records stages of a marked basis. The metric still determines which local blocks pass. The second equation encodes individual subgroups once those blocks have been enumerated.
- **Agreement domains.** The referee asked for more detail about successive replacements in §7. Each equality test is pulled back to the original input by composing it with the preceding maps. Stacking the resulting tests gives their common kernel. Theorem 7.1 applies to any saturated subgroup of positive rank.

The report also flags three missing titles in the [parsed citation data](https://certxiv.org/api/v1/papers/certxiv:2612.00067v4). The [BibTeX file](references.bib) supplies all three titles (`coulangeonNebe2020`, `baakeZeiner2017`, `goldsteinMayer2003`). Crossref resolved all three DOIs.

## Verification record

certXiv awarded **[TCB-0](https://certxiv.org/objects/verifications/job-4b130bac6351/YBX7CYK3H5QOZ2TE3JQKF2L775/report.json)** for the pinned Lean replay. The runner checked 31 Lean modules and ran all three Python scripts. The AI referee could inspect only seven repository files, one of them partially.

## Reproduce the checks

Use [kummahiih/arithmetic-flag-control-lean](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5) at commit `d8b218869bb19c357bb43aade12db5f62ae6e9b5` for this revision. It has a root Lake project, [named claims](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean/AClaims.lean), an [axiom audit](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/checks/Audit.lean) and [three standard-library checks](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/certxiv.json). Its README maps the paper to proof files.

```sh
git clone https://github.com/kummahiih/arithmetic-flag-control-lean.git
cd arithmetic-flag-control-lean
git checkout --detach d8b218869bb19c357bb43aade12db5f62ae6e9b5
sh replay.sh
```

Lean 4.34.0 verifies the arithmetic solver given the stated block data and the two directions of the word construction. It also checks the independent digit representation and the reader for a positive enumerated family. The paper proves the geometric inputs, the lower bound on word length and the mixed-radix interpretation of Hermite columns. Python checks finite instances independently.

The [claim mappings](arithmetic-v4-claims.json) contain 41 source quotations and their dependencies. Nineteen entries name Lean declarations, including the conditional minor bound in [RootRowSum](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/lean/RootRowSum.lean). The [journal record](https://certxiv.org/abs/certxiv:2612.00067v4#claims-heading) links 15 of those 19 claims to individual kernel checks. Four declarations appear in the [axiom audit](https://github.com/kummahiih/arithmetic-flag-control-lean/blob/d8b218869bb19c357bb43aade12db5f62ae6e9b5/checks/Audit.lean) but lack individual verification records.

| Claim | Lean declaration |
| --- | --- |
| [Sum of squared minors](https://certxiv.org/abs/certxiv:2612.00067v4#claim-row-minor-sum) | `RootRowSum.minor_bound` |
| [Implied arrows](https://certxiv.org/abs/certxiv:2612.00067v4#claim-implied-arrows) | `ArithmeticFlagControlResults.implied_arrows` |
| [Block encoding](https://certxiv.org/abs/certxiv:2612.00067v4#claim-block-encoding) | `ArithmeticFlagControlResults.block_encoding` |
| [Subgroup roots](https://certxiv.org/abs/certxiv:2612.00067v4#claim-subgroup-roots) | `ArithmeticFlagControlResults.subgroup_roots` |

The journal also lists 15 separate entries from `AgreementLiftCount`. Those entries bring the displayed total to 56. The 41 author mappings include 22 claims supported by the text or finite examples alone.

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
