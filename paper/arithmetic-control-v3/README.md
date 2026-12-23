# Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains

Pauli Rikula · Revision 3 · Draft for review · 23 December 2026

[Read the paper](arithmetic-flag-control-v3.pdf) · [LaTeX](arithmetic-flag-control-v3.tex) · [References](references.bib) · [Proof snapshot](https://github.com/kummahiih/python-lattice-filtration-equations/tree/b5f303f2c951b4cdc63f14d273af61577ddc87b3) · [Published v2](../arithmetic-flag-control-v2.pdf)

For a fixed rational flag, the minimum index is the product of the componentwise least feasible tuple. Every minimizer has that tuple. Different HNF residues can give different minimizing subgroups. The formalization computes the tuple from local witnesses, enumerates subgroups and proves both the kernel and ambient counts in adapted integral coordinates.

## Reproduce the proofs and examples

Use Lean 4.34.0 as pinned in [lean-toolchain](../../lean-toolchain), a POSIX shell and Python 3.10 or later. No Mathlib or third-party Python packages are needed for this replay. From the repository root run

```sh
sh paper/arithmetic-control-v3/replay.sh
```

[The script](replay.sh) builds the paper targets, replays all nine new modules with Lean's kernel checker, runs [34 axiom queries](Audit.lean) and executes the original and new Python checks independently. A compiler error, kernel replay failure or Python failure stops the script. Inspect the printed dependencies. In the checked snapshot the only axioms listed are subsets of `propext`, `Quot.sound` and `Classical.choice`. The axiom list does not describe the hypotheses of each theorem. Those are in the declarations below.

For the PDF, run the following command from this directory with a standard TeX Live installation including latexmk, BibTeX, Latin Modern and the LaTeX extra packages.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error arithmetic-flag-control-v3.tex
```

## From a local witness to the minimum

Let the next block have rank $s$ and squared covolume $D$. Given the preceding slope $\lambda$, take any semistable witness of index $w$. Corollary 4.3 bounds the first admissible index $g$ by

```math
h=1+\left\lfloor\frac{\lambda^s}{\sqrt D}\right\rfloor,
\qquad d=\left\lceil(h/w)^{1/s}\right\rceil,
\qquad h\le g\le wd^s.
```

The left endpoint excludes equality. Dilation by $d$ certifies the right endpoint. In Section 8.1 a witness of index two gives the interval from three to eight. Three fails, and four already succeeds. The number of HNFs to test at each index can still be large.

Use one common scaling of the Gram matrices before integer comparisons. A block of rank $s$ then has determinant multiplied by the $s$-th power of that scale. The Lean solver takes positive integer determinants, a local Boolean test and one normalized seed whose positive dilates pass. No feasible flag or precomputed table of local counts is required.

| Manuscript | Proof entry points | Scope |
| --- | --- | --- |
| §§2–3 | [IndexCharts](../../lean/IndexCharts.lean), [ChartSubgroups](../../lean/ChartSubgroups.lean) | The recursive integral chart enumeration is exhaustive and duplicate-free. Finite coset transversals give the index and a unique chart. |
| Lemma 3.1 | [BlockQuotientMetric](../../lean/BlockQuotientMetric.lean), [AgreementLiftCount](../../lean/AgreementLiftCount.lean) | Prefix shifts cancel given orthogonal residuals. The two diagonal charts give the kernel intersection and projected image in adapted coordinates. |
| Theorem 3.2 | [FlagRealizations](../../lean/FlagRealizations.lean) | `passes_iff`, `fiber_length` and `family_count` connect a direct test on diagonal charts to the sum over ordered tuples. `Family.subgroups_spec` transfers this to actual subgroups. |
| Lemma 4.1 and Theorem 4.2 | [RootStabilityMargin](../../lean/RootStabilityMargin.lean) | The sharp uniform factor $4/3$, the choice $\epsilon=1/(16n^2)$ and the implication from the two cleared determinant bounds. The minor estimate takes a nonzero pivot and signed replacement identities. |
| Corollary 4.3 and Theorem 5.1 | [ScaledThreshold](../../lean/ScaledThreshold.lean), [BoundedFlagSearch](../../lean/BoundedFlagSearch.lean), [FlagRealizations](../../lean/FlagRealizations.lean) | `scale_chart` checks the power of the scale. `pick_spec` proves both endpoints and leastness. `solve_spec` and `realization_minimum` give componentwise domination, equality of index tuples at the minimum and the full multiplicity. |
| Proposition 6.1 | [StabilityCoordinateBounds](../../lean/StabilityCoordinateBounds.lean), [ExteriorStage](../../lean/ExteriorStage.lean) | Given exterior validity, norms, homogeneity and coverage of the threshold box including ties, `test_iff` proves equivalence to the all-vector test. `local_iff` builds a stage from a single passing seed. |
| Theorem 7.1 | [AgreementLiftCount](../../lean/AgreementLiftCount.lean), [FlagRealizations](../../lean/FlagRealizations.lean) | `splitLift_spec` constructs an index-preserving lift. `ambient_subgroups` proves the divisor sum for distinct subgroups tested on the actual intersection. `ambient_optimum` specializes the minimum to the computed flag. |
| Corollary 5.2 and Table 1 | [FlagExamples](../../lean/FlagExamples.lean) | Closed proofs for the cubic tuple, index 24 and 12 minimizers, their ambient multiplicity, and the unfiltered rank-three counts. |

The paper supplies the Euclidean arguments. These include the classical canonical-filtration theorem, construction of an adapted basis and projected metrics, the real rounding and form bounds, the general compound and exterior interpretation, and the construction of the geometric inputs above. The intrinsic proof by sections in Lemma 3.3 is a second mathematical proof of the multiplicity. Lean uses Hermite residues. It makes no claim about Python execution or the optional equidistribution argument.

## What the finite checks establish

- [The existing verifier](../../verify_arithmetic_flag_control.py) compares exterior and primal/dual rank-three tests, replays both tables, checks every accepted index-eight lift family, and tests congruences, ties, root examples and the middle-rank obstruction.
- [The additional verifier](verify_flags.py) checks consecutive leading Gram determinants on all 201,677 cubic HNFs of index at most 24, across 408 ordered diagonals. Only the twelve claimed HNFs pass. It also checks the seven planar shear witnesses.
- For each of the coordinate and tilted agreement kernels, the new verifier processes 12,615 ambient HNFs. It computes the intersection by congruences and checks every lift family, including those that fail the flag criterion. The tilt transports the same metric and maps by a unimodular change of coordinates. These are two finite coordinate checks of the same example.

| Index | 1 | 2 | 3 | 4 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Kernel realizations | 0 | 0 | 0 | 4 | 8 |
| Ambient realizations in either chart | 0 | 0 | 0 | 16 | 80 |

## Source and replay history

The [v2 archive](../arithmetic-flag-control-verification-v2.zip) is preserved. Its cubic script first selects increasing diagonals. Its ambient example uses the adapted prefix. The new verifier removes those shortcuts for these instances.

The two reports below each name [companion commit ba35705b50](https://github.com/kummahiih/arithmetic-flag-control-verification/tree/ba35705b50e31ff6139069ee51ff5aaee38122d1), record three successful Python runs with networking disabled and list zero Lean files. The [later comparison](https://github.com/kummahiih/arithmetic-flag-control-verification/compare/ba35705b50e31ff6139069ee51ff5aaee38122d1...6387f226bc0cd0544390d2de1762bab0b5dd3da9) changes documentation, citation data and checksums. The reports apply only to the earlier commit. Neither is evidence of a v3 run.

| Report inspected | SHA-256 of JSON |
| --- | --- |
| [Sandbox](https://certxiv.org/objects/verifications/job-a025eff9ffa3/YXRT2J57XA2MU2LAKZ47XHELSD/report.json) | `61bf2172a1e28e87f1db7984734b3d6d62e9ef032f4636ff304d1b5266335b37` |
| [Actions](https://certxiv.org/objects/verifications/job-1254892fe8e3/ZGOK2M6NTFTJEWBUU45LFGSR6G/report.json) | `d0c666c04e7f7e5f4133d19420a8ab2c73f84d24d90d6ed6019e5230af83fef8` |

Section 9.1 uses [Einsiedler, Mozes, Shah and Shapira, Theorem 5.3](https://doi.org/10.1112/S0010437X15007605) for specified Smith types. The cyclic type exists at every integer index. A separate averaging argument treats all subgroups at that index. The constructive search in Sections 4–6 is independent of these limits.
