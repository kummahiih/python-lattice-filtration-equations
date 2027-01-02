# Third quality control review

**2 January 2027 · [Reviewed main at fbe4d28](https://github.com/kummahiih/python-lattice-filtration-equations/commit/fbe4d28da157505471fe0ec7e05d4e180f141c05)**

[Findings](#findings) · [Publication inventory](#publication-inventory) · [Mathematical checks](#mathematical-checks) · [Lean audit](#lean-audit) · [Handoff](#handoff)

**Three reproducible P1 defects.** A noncanonical flag passed as canonical, a
graph witness survived a change of input, and a failed parser could skip
kernel replay. Review the three fixes independently. The sampled proofs,
journal records and finite replays yielded no confirmed P0 error or reason
to revise a published result. This assessment does not certify every theorem,
citation, implementation or experiment.

The revision above applies to **each finding**. Main still matched the supplied
revision when checked. No PR was open at the outset. The [first review](quality-control.md)
covers resolved QC-01–11. The [second](quality-control-followup.md) records
the corrections for QC-12–17. Checked that PRs #338–#343 merged and sampled
their current regressions, including actual observable transcript replay.
PRs #412–#414 were already merged. The status below records proposals at
review time. Each branch starts from the same main.

## Findings

| ID | Priority | Risk | Correction or next action |
| --- | --- | --- | --- |
| [QC-18](#qc-18) | P1 | False graph evidence | [#415](https://github.com/kummahiih/python-lattice-filtration-equations/pull/415) proposed |
| [QC-19](#qc-19) | P1 | Successful audit driver with zero replays | [#416](https://github.com/kummahiih/python-lattice-filtration-equations/pull/416) proposed |
| [QC-20](#qc-20) | P1 | False canonicality and inexact dual | [#417](https://github.com/kummahiih/python-lattice-filtration-equations/pull/417) proposed |
| [QC-21](#qc-21) | P2 | Wrong tensor manuscript | [#418](https://github.com/kummahiih/python-lattice-filtration-equations/pull/418) proposed |
| [QC-22](#qc-22) | P3 | Stale word-lattice edition | [#418](https://github.com/kummahiih/python-lattice-filtration-equations/pull/418) proposed |
| [QC-23](#qc-23) | P2 | Ambiguous probability comparison target | [Review PR][review] adds finite comparison and clarification. General proof open |
| [QC-24](#qc-24) | P2 | Exact pruning input fails conversion | [Recorded][review], fix open |
| [QC-25](#qc-25) | P2 | Pruning comparison can change unnoticed | [Recorded][review], tests open |
| [QC-26](#qc-26) | P3 | Obsolete theorem locator | [Recorded][review], correction open |

[review]: https://github.com/kummahiih/python-lattice-filtration-equations/pulls?q=is%3Apr+head%3Aqc3%2Fthird-review

### QC-18

In [graph_relations.py](../src/lattice_filtration_equations/graph_relations.py)
take `good, = collective_candidates(example(1))[1]` and
`near = direct_grouping(example(1, perturb=True))`. With `dataclasses.replace`,
both `replace(near, relation=good.relation).verify()` and
`replace(good, groups=()).verify()` returned true. The extra edge changes
the residual to `(1, 0, 0, 0, 0)` and the norm from 4 to 5. The valid direct
grouping must survive while both altered records fail.

`Derivation.verify` checked output edges and context without binding the
intermediate evidence. #415 reconstructs signed column cancellation, norm
contributions, groups, stars, ports and connectors from the input. Ten
mutation failures reproduced before correction. All nine graph tests then
passed normally and with `-O`, plus nine saturation tests and the chapter XIII
example and doctest. This concerns graph evidence. The quotient bridge had
its own arithmetic check. No published conclusion changes.

### QC-19

In [check_persistence.sh](../ci/check_persistence.sh), feed the real driver
a successful audit with five roots and one local dependency, an `awk` that
exits 42 and the expected negative diagnostic. Exit status was zero without
one `leanchecker` invocation. Process substitution hid the producer status
from `mapfile`. The original root checks read the raw log.

#416 checks extraction directly, compares the entire ordered list against
the audit output and requires every root in the parsed list. The positive
control in `tests/test_persistence_replay.py` requires all six calls. Failures,
empty output, omitted roots, lost dependencies and same-length substitutions
must fail. The two driver tests and shell syntax check passed after correction.
These fixtures simulate Lake. See [real replay evidence](#lean-audit) below.
No missed proof in the inspected historical run or affected publication was found.

### QC-20

In [coupled_examples.py](../src/lattice_filtration_equations/coupled_examples.py),
use `certify_flag` on the Gram diagonal `(16, 10, 10)`, the identity basis and
ranks `(0, 1, 3)`. Replace just the line's `det_squared` by `Fraction(Byte(16))`
using the [test scalar from #417](https://github.com/kummahiih/python-lattice-filtration-equations/blob/575536ee6b2574d69c7eba9cdb0b075f10880e56/tests/test_native_rationals.py)
whose power operation reduces modulo 256.
Replay correctly accepts the same quotient data. Canonicality wrongly becomes
true. The first cross power wraps to zero although `16**2 > 10**2`.
The actual proper stage is the last coordinate plane. Even a tied diagonal
`(16, 16, 16)` admitted a false split. An ordinary integer determinant of 10
also triggered floating division in the dual reciprocal.

#417 normalizes accepted integer and fraction determinants in
`QuotientCertificate` before comparison and inversion. Invalid types still
fail. This extends QC-12 to externally supplied records. Three failures
reproduced before correction, then 69 targeted tests passed, including ties,
both orders and dual reciprocals through `10**500`. Five exactness tests
passed with `-O`. The coupled example, doctest and isolated
`verify_arithmetic_flag_control.py` passed. No change to a paper value was found.

### QC-21

**E · Reproducibility.** [Tensor filtrations and digital filter cascades v2](https://certxiv.org/pdf/certxiv:2612.00183v2.pdf),
§7.1 and Table 1, pp. 13–14. The [paper index](../paper/README.md) used the
replayed proof commit `4f97313` for the TeX too. That text counts 327 public
source theorems, 1,780 declarations and 35 modules. The journal counts
334, 1,810 and 37 and includes the longer catalogues row with
`Filter.clears_iff_run` and `Filter.physical_minimum`. The indexed TeX digest
starts `3a1026f3`. The journal expects `42c7b151`.

#418 uses the matching [manuscript snapshot](https://github.com/kummahiih/tensor-cascade-obstructions/tree/66c2d5ec1f20f9070cd1c433d06b49aa4fd73f00)
for source and PDF and preserves the verified proof pin. Both full digests
match the edition evidence. The defect is in the index. No theorem,
dependent calculation, verification archive or edition needs revision.

### QC-22

**F · Editorial.** [Online lattice geometry of words v3](https://certxiv.org/pdf/certxiv:2612.00054v3.pdf),
p. 1, title and abstract. The index and [research comparison](openai-math-neighbors.md)
still described journal v2 and its Python verification as current. Zenodo
v3 belongs to that earlier journal edition. The journal now records v3
with separate Lean and [Python](https://certxiv.org/objects/verifications/job-9b40c5c84671/42P6VMIJQACTYRK7ECN5LS6MJX/report.json) reports at `e131c35`. The PDF's “Candidate”
label predates the replay. Use the edition evidence for certification.

#418 separates the two journal editions and retains the archive. Its
opt-in `python -I -S ci/check_paper_editions.py` failed on QC-21 and QC-22
before correction and passed all 13 entries afterwards. It checks live
editions, PDF hashes, successful TCB-0 commits and direct pinned GitHub TeX
on the journal lines. Nineteen offline tests passed. The child checksums,
word and growth scripts and local word verifier passed, including 21,844
words and 666 capacity checks. No change to the result or new edition indicated.

### QC-23

**C · Incomplete formalization.** [CCXXX §10](extremal-verification.md#probability-certificate)
needs a precise equivalence target. [Replay.run](../geometry/Persistence/Probability.lean)
sets its cubic flag if every exposed cut qualifies. Python
[`_component`](../src/lattice_filtration_equations/probability_bounds.py)
also uses forced reverse order or coincident bounds and combines the
certificates over components. Both flags promise attainment when true.
False leaves the issue undecided.

Take prime 2 and (rank, squared covolume) pairs `((2, 1), (1, 2))`.
In [smallPrice](../geometry/Persistence/PriceInput.lean), `Q=4, e=4, m=2`.
The strict test `4**12 < (4/3)**12` fails. A first drop on the left would
make the means equal. The right drop must come first, forcing the unique
first plane, with three possible lines in it. Thus **3 of 21** histories
pass both tests. The reference flag is false by definition and Python
returns true at the exact probability 1/7. This is a counterexample to
record equality, with no error in the probability or published bound.

The [new regression](../tests/test_probability_bounds.py) enumerates actual
ambient flags by kernels, intersects each prefix with the old spans and
projects to the grades. Every adjacent test sees the same history. It
compares strict powered means and the sufficient events directly, without
the optimized insertion weights or endpoint tables. A separate local
enumeration built chains upwards by adjoining a point. Both endpoints
matched for 240 profiles over primes 2 and 3, total rank 2–4. In this grid
156 pass every cutoff, 64 more have exact bounds and 20 have neither.
With at most three grades there is at most one nonempty run of exposed
cuts. For longer profiles prove endpoint equality and justify **each**
additional true flag component by component. This comparison uses the Lean
definitions on paper. There was no local execution of Lean.

### QC-24

[neural_pruning._matrix](../src/lattice_filtration_equations/neural_pruning.py)
accepts a fraction but forwards its fixed-width components to SymPy.
On Python 3.12.16 with SymPy 1.14.0 and NumPy 2.3.5, set
`q = Fraction(np.int8(127), np.int8(13))` and call
`refit([[q]], [[1]], [0])`. The conversion raises a PythonMPQ `TypeError`.
The native fraction gives the required squared error 16129/169, since no
regressor survives. Normalize the components before constructing
`ImmutableMatrix`. Add a native-versus-foreign regression using a test
scalar, retaining float rejection and avoiding a new dependency. No silent
wrong answer or effect on the archived pruning data established.

### QC-25

**E · Regression coverage.** [Pruning v1](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf),
§8 p. 12, row 4 and the following paragraph. For flag versus score, the
stored local losses are 5.917 versus 8.454, accuracies 95.71% versus
94.55%, and logit errors 168.375 versus 150.186 at the printed precision.
The flag wins the first two comparisons and loses the third.

Change just `rows["4"]["flag"]` in an in-memory copy of `scalar.json`
with `update(train=9, correct=0, loss=1)` when the test loads it.
All seven [pretrained tests](../tests/test_pretrained_pruning.py) still
pass. The neighboring vetoes preserve the guard. [report](../paper/neural-pruning/reachability.py)
prints the wins but checks reachability. Assert all seven printed rows,
the logit pair, scalar win at four and grouped wins at eleven in fits
1, 2, 3 and 5. The altered record must fail. The real records agree.
This checks stored measurements only. No fresh model inference or new
edition is implied.

### QC-26

**F · Editorial.** The [experiment guide](../paper/neural-pruning/README.md#L144)
and [diagnostic](../paper/neural-pruning/experiment.py#L189) call the
conditional transfer bound Theorem 4. In pruning v1 the bound is Theorem 6
on p. 8. Proposition 4 on p. 6 concerns opposite decisions. Update both
locators to “Theorem 6 (conditional transfer)” and check against the
published heading and discussion on p. 11. The number drift affects
navigation only. No measurement, proof or edition change is needed.

## Publication inventory

The edition links open the journal PDFs. Each verification link pins the
dedicated repository at the commit in the successful replay report. For
all 13, the recorded grade was TCB-0, the report indicated Lean kernel
replay and the downloaded PDF matched the edition SHA-256. For the four
first editions the report supplies the commit where the edition lacks
a source SHA. This reads the recorded results and checks pinned sources.
It does not rebuild 13 Lean projects.

**Mappings** counts author mappings verified at declaration scope over
all author mappings. **Records** counts all verified claim records over all
records, including direct declarations. A dash means no author mappings.
Use the linked evidence for assumptions and each individual claim.
Zero verified mappings can coexist with substantial proofs. Neither
ratio measures the fraction of a paper proved.

| Edition | Verification | Report | TeX match | Mappings | Records | Checked scope and limit |
| --- | --- | --- | --- | ---: | ---: | --- |
| [2701.00007v1](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf) | [866414764a](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58) | [TCB-0](https://certxiv.org/objects/verifications/job-f9d866b177b5/RHQDIYPEEDHOICEASQ73BXN75O/report.json) | [trim LF](https://github.com/kummahiih/guarded-lattice-pruning-lean/blob/866414764a239ce77de14ea8d86f237bea8d4f58/publication/guarded-lattice-pruning-lean-v1.tex) | 43/43 | [58/58](https://certxiv.org/api/v1/papers/certxiv:2701.00007/editions/1/evidence) | Pruning · safe paths from two orders. Held-out data are empirical. |
| [2612.00235v1](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf) | [d81802fcf7](https://github.com/kummahiih/lattice-stage-price-certificates-lean/tree/d81802fcf7cdda21e3b9ec4effc7276d638861f3) | [TCB-0](https://certxiv.org/objects/verifications/job-22231c382156/YMEPM6U234O57RAHIFEFTBVMUL/report.json) | [trim LF](https://github.com/kummahiih/lattice-stage-price-certificates-lean/blob/d81802fcf7cdda21e3b9ec4effc7276d638861f3/publication/price-certificates.tex) | 44/44 | [52/52](https://certxiv.org/api/v1/papers/certxiv:2612.00235/editions/1/evidence) | Prices · finite interval cover. Application needs joint attainment. |
| [2612.00232v1](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf) | [f3bd9178f1](https://github.com/kummahiih/matroid-representation-compatibility-lean/tree/f3bd9178f178acb9d3b33167e50b8a9e759ba8e1) | [TCB-0](https://certxiv.org/objects/verifications/job-46cd5aff21e6/7S6JXYOYSFZTVPWCDMLHJJX7CA/report.json) | [trim LF](https://github.com/kummahiih/matroid-representation-compatibility-lean/blob/f3bd9178f178acb9d3b33167e50b8a9e759ba8e1/publication/matroid-compatibility.tex) | 18/18 | [33/33](https://certxiv.org/api/v1/papers/certxiv:2612.00232/editions/1/evidence) | Matroids · abstract mixed ranks. Check geometric realization separately. |
| [2612.00231v1](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf) | [19861543b5](https://github.com/kummahiih/forced-lattice-stages-lean/tree/19861543b5d62e126016d1eae1be91f22d27f166) | [TCB-0](https://certxiv.org/objects/verifications/job-6ec87626acef/JR2MSORG64W4OBLXVTMH2IWCI6/report.json) | [trim LF](https://github.com/kummahiih/forced-lattice-stages-lean/blob/19861543b5d62e126016d1eae1be91f22d27f166/publication/forced-lattice-stages.tex) | 7/7 | [22/22](https://certxiv.org/api/v1/papers/certxiv:2612.00231/editions/1/evidence) | Forced stages · dual slope comparisons under the stated hypotheses. |
| [2612.00225v2](https://certxiv.org/pdf/certxiv:2612.00225v2.pdf) | [f406606977](https://github.com/kummahiih/coordinate-excess-entropy-lean/tree/f40660697751965c05fb87b21e1d7a5692984894) | [TCB-0](https://certxiv.org/objects/verifications/job-ab4bea3010ba/LTKMDFOC5G4KZO24QNNG2GR4T2/report.json) | [v1 only](https://github.com/kummahiih/coordinate-excess-entropy-lean/blob/f40660697751965c05fb87b21e1d7a5692984894/paper/Coordinate-excess-entropy.tex) | 15/20 | [26/31](https://certxiv.org/api/v1/papers/certxiv:2612.00225/editions/2/evidence) | Entropy · finite uniform blocks. Shannon limits remain written arguments. |
| [2612.00210v2](https://certxiv.org/pdf/certxiv:2612.00210v2.pdf) | [88e13c0cb4](https://github.com/kummahiih/grh-lean-selected-rank/tree/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe) | [TCB-0](https://certxiv.org/objects/verifications/job-dc9a3823da0c/RY7567ZNGNL3IR75FYW5UBJFMB/report.json) | [exact](https://github.com/kummahiih/python-lattice-filtration-equations/blob/87c6d396bdbb19a47c717451716e2ab17a9e35e3/paper/selected-rank/selected-rank.tex) | 13/13 | [13/13](https://certxiv.org/api/v1/papers/certxiv:2612.00210/editions/2/evidence) | Selected rank · conditional comparison with external arithmetic inputs. |
| [2612.00183v2](https://certxiv.org/pdf/certxiv:2612.00183v2.pdf) | [4f97313daf](https://github.com/kummahiih/tensor-cascade-obstructions/tree/4f97313daf4a30ddcd1b557a48491f3ec37b88ab) | [TCB-0](https://certxiv.org/objects/verifications/job-215d008e2f34/2MK2I6TEDVAS3D4BPQJ7CRQE6F/report.json) | [exact](https://github.com/kummahiih/tensor-cascade-obstructions/blob/66c2d5ec1f20f9070cd1c433d06b49aa4fd73f00/paper/tensor-cascade-obstructions.tex) | 64/64 | [79/90](https://certxiv.org/api/v1/papers/certxiv:2612.00183/editions/2/evidence) | Tensors · balanced scores and digital filter transport. See QC-21. |
| [2612.00067v4](https://certxiv.org/pdf/certxiv:2612.00067v4.pdf) | [d8b218869b](https://github.com/kummahiih/arithmetic-flag-control-lean/tree/d8b218869bb19c357bb43aade12db5f62ae6e9b5) | [TCB-0](https://certxiv.org/objects/verifications/job-4b130bac6351/YBX7CYK3H5QOZ2TE3JQKF2L775/report.json) | [exact](https://github.com/kummahiih/python-lattice-filtration-equations/blob/fbe4d28da157505471fe0ec7e05d4e180f141c05/paper/arithmetic-control-v4/arithmetic-flag-control-v4.tex) | 15/41 | [15/56](https://certxiv.org/api/v1/papers/certxiv:2612.00067/editions/4/evidence) | Arithmetic control · greedy index conditions require local geometric inputs. |
| [2612.00054v3](https://certxiv.org/pdf/certxiv:2612.00054v3.pdf) | [e131c35d85](https://github.com/kummahiih/online-word-lattice-lean/tree/e131c35d852d76ed5b29970be0146c503a45eeb2) | [TCB-0](https://certxiv.org/objects/verifications/job-e5959811727d/EJ2YJB7MK3NQBOPQPFSYMWZNJU/report.json) | [exact](https://github.com/kummahiih/online-word-lattice-lean/blob/e131c35d852d76ed5b29970be0146c503a45eeb2/paper/online-word-lattices.tex) | — | [15/15](https://certxiv.org/api/v1/papers/certxiv:2612.00054/editions/3/evidence) | Words · prefix fold. Python has a separate replay. |
| [2612.00136v2](https://certxiv.org/pdf/certxiv:2612.00136v2.pdf) | [f7c2b34b0f](https://github.com/kummahiih/lattice-root-probability-prime-sieve/tree/f7c2b34b0f4d262660b3bff9e44fd4c6b2c5253f) | [TCB-0](https://certxiv.org/objects/verifications/job-34b51393c60c/3Y3VOCRXLNNPSMZTZK7NJZERLT/report.json) | [exact](https://github.com/kummahiih/python-lattice-filtration-equations/blob/fbe4d28da157505471fe0ec7e05d4e180f141c05/paper/root-tower/root-tower.tex) | 15/43 | [15/58](https://certxiv.org/api/v1/papers/certxiv:2612.00136/editions/2/evidence) | Dyadic tower · jump arithmetic. Lifting a whole flag is separate. |
| [2612.00135v3](https://certxiv.org/pdf/certxiv:2612.00135v3.pdf) | [54971a57f5](https://github.com/kummahiih/Probability-root-prime-sieve/tree/54971a57f58fbe4b9c215ddd28e9f8385d13bf89) | [TCB-0](https://certxiv.org/objects/verifications/job-1f25d0aef6fc/HPZYVAEEA3UM5YO2SSTVITQMUG/report.json) | [exact](https://github.com/kummahiih/python-lattice-filtration-equations/blob/fbe4d28da157505471fe0ec7e05d4e180f141c05/paper/sieve-mean-square/sieve-mean-square.tex) | 0/6 | [15/21](https://certxiv.org/api/v1/papers/certxiv:2612.00135/editions/3/evidence) | Moving sieve · bounded reconstruction. Analytic mean square is separate. |
| [2612.00128v4](https://certxiv.org/pdf/certxiv:2612.00128v4.pdf) | [2139568cdf](https://github.com/kummahiih/prime-sieve-functions/tree/2139568cdf086313be0a2c6f37333c6ac2a94167) | [TCB-0](https://certxiv.org/objects/verifications/job-a0a214638d30/PSTQIPGBB2JXN7VHS5JOE2CTLW/report.json) | [exact](https://github.com/kummahiih/python-lattice-filtration-equations/blob/fbe4d28da157505471fe0ec7e05d4e180f141c05/paper/sieve-family-v4/sieve-family.tex) | 0/55 | [15/70](https://certxiv.org/api/v1/papers/certxiv:2612.00128/editions/4/evidence) | Ordered sieve · threshold conditional on separation of the family. |
| [2612.00131v4](https://certxiv.org/pdf/certxiv:2612.00131v4.pdf) | [723a530f8e](https://github.com/kummahiih/quantum-sieve-verification/tree/723a530f8e72829809d457c7481656d7cbb1c451) | [TCB-0](https://certxiv.org/objects/verifications/job-e402c7c9025b/NOMFYBQKHRHGBKCYLI3KGDTG3Y/report.json) | [footer](https://github.com/kummahiih/quantum-sieve-verification/blob/6ceccef03929a181bc687f7ce6c134d950e45b17/revision/quantum-sieve.tex) | 17/17 | [32/32](https://certxiv.org/api/v1/papers/certxiv:2612.00131/editions/4/evidence) | Quantum sieve · finite Weyl error and support model under its assumptions. |

For **trim LF**, removing trailing line feeds from the pinned TeX recovers
the recorded digest. The seven exact and four trimmed sources also have
matching PDFs. The entropy child stores v1. Read the v2 PDF directly,
especially pp. 9–11. The quantum replay snapshot contains v3. In the linked
later draft, changing the footer “Verification draft” to “Version 4”
recovers the v4 TeX digest. The selected-rank link uses the historical
source. A later working copy changes p. 13. Keep these distinctions when
replaying from a clean checkout.

No confirmed false theorem (A), incomplete written proof (B) or materially
overstated certification (D) emerged from the sample. Incomplete formal
coverage (C) and reproduction or editorial issues (E, F) require different
remedies. In particular, a missing declaration mapping cannot settle the
truth of a statement.

## Mathematical checks

These are selected proof steps and tests of the hypotheses. The pinned
papers and proof projects above give the versions used.

- **Canonical stages.** For a positive integral diagonal Gram, Cauchy–Binet
  writes a rank-k squared volume as a sum of squared integral minors times
  k-fold diagonal products. Some minor has absolute value at least one.
  The smallest k entries attain the lower bound. Equal entries make one
  polygon edge. [canonical_filtration](../src/lattice_filtration_equations/filtration.py)
  also supports integral binary forms by reduction. The
  [small rational solver](../src/lattice_filtration_equations/crystal_filtration.py)
  handles ranks 1–3. Saturation matters even for a line, since doubling
  its generator preserves the span and changes its index.
- **Arithmetic control.** In [realization_minimum](../lean/FlagRealizations.lean#L176)
  a competing normal chart must pass the stated local tests. Lowering the
  previous index to its greedy value preserves feasibility of the next
  competing choice. Induction gives componentwise domination. Positive
  factors force equality of every index at equal product. The count at the
  optimum is a weight and can exceed one. Uniqueness concerns the tuple.
  Establish the local tests geometrically before using this for a lattice.
- **Arithmetic persistence.** For a proper nonzero old vertex and positive
  modulus, [persistence](../geometry/Persistence/Finiteness.lean#L288)
  shifts the worst incoming slope up by the base-two log of the modulus
  and leaves the worst outgoing slope unchanged. An integral splitting
  realizes both in one intermediate lattice. Only then can one exchange
  “for every lattice” and “there exists a strict price”. Equality gives
  weak support and loses strict exposure. On positive diagonal entries
  grouped into adjacent squared lengths x, y the test is `m**2 * x < y`.
  Sorting all tuples of lengths 1–4 over `(1, 2, 4, 9, 16, 10**70)` and
  testing moduli 1, 2, 4 gave 4,662 matches with `stage_persistence` and
  its threshold replay. This concerns spans throughout the interval.
- **Extremal persistence.** The two tests incident on a grade see one
  flag. In a binary plane, the joint endpoint table has masses 2 and 1
  on `(1, 1)` and `(2, 0)`. Independent marginals assign mass to impossible
  pairs. Even pointwise equality of weights under a map cannot justify
  changing variables if both equiprobable outcomes map to one. The
  [adaptive argument](adaptive-flags.md) uses reindexing with an inverse.
  QC-23 compares counts through rank four.
- **Coordinate excess entropy v2, Lemma 2.** With one uniform coset and
  conditionally independent uniform draws, the first projected letter
  identifies its projected class. Equal fibers give p equiprobable classes
  and b fresh choices at every step, hence `p * b**n` equally likely words
  for positive n. Reusing the first draw preserves uniform marginals but
  gives only `p * b` words. The finite count alone gives no unrestricted
  subspace optimization or general entropy-limit theorem.
- **Forced stages v1, Theorem 7.** In `Example.slope_thresholds` the
  same-lattice comparison and the cross comparison over two fitting
  lattices have distinct constants. At prime 83 and q = 14 the cross
  bound 47,059,600 is below 47,458,321, which is below the joint bound
  48,404,160. Individual strict winners need not admit a common price.
- **Matroid compatibility v1.** The mixed rank constraints in
  `Combined.free_combination_iff` require one common retained boundary
  certificate. Factoring through colorings gives the forward witness and
  gluing with that witness gives the reverse implication. Two disjoint
  singleton profiles on each side permit a diagonal relation with both
  projections full and no off-diagonal pairs. Separate feasibility fails.
- **Finite prices v1, Theorem 1.1.** On a finite nonempty family of
  feasible pairs with positive gaps, joint attainment makes each worst
  open interval necessary. Containment gives sufficiency. Pierce just
  left of the smallest right endpoint, above every smaller left endpoint.
  The surviving intervals lie to its right, giving disjoint witnesses by
  induction. For realizations (0, 2) and (1, 3) alone, prices 0.5 and 2.5
  work yet miss the interval (1, 2) formed from separate extrema.
- **Tensor v2, Theorem 2, pp. 3–4.** In the four strict comparisons
  `12 → 21`, `23 → 14`, `34 → 43`, `41 → 32`, every row and column
  occurs once on each side. Summing contradicts strict additive scores.
  Recomputed the twelve increasing sums for each of the eight single
  deletions. Restricting one such witness covers every proper rectangle.
- **Pruning v1, Theorem 5.** Forward and backward reachability at a
  flag prefix let the two paths splice there. Every safe selector must
  choose score when the flag is unreachable. The feasible best path
  therefore minimizes loss at every rank among safe two-order paths.
  [NeuralReach.optimal](../lean/LatticeFiltration/NeuralReach.lean#L151)
  does not optimize over all masks. Replayed 7,199 order and comparison
  cases and six stored fits. QC-25 separates local and logit objectives.
- **Ordered sieve v4.** Under the witness and separation assumptions of
  `SieveRank.Family.threshold`, a later rival shares the first r + 1
  positions. Erasures can hide d further positions and the two error
  budgets cover 2e. Splicing attains ambiguity up to that length. The
  next position separates, giving `r + 2 + 2*e + d`. Full pruning has
  a finite rival at each fixed length. The arithmetic separation input
  must be supplied.
- **Words v3.** A scattered pair exists exactly when the first occurrence
  of its first letter precedes the last of its second. The strict test
  distinguishes `aa` from `a`. Appending extends the relation by the
  new final column using the old support. `WordLattice.all_prefixes`
  identifies the fold's determinant and a lower bound with an attaining
  vector for every nonempty prefix. The empty query is `(1, none)`.
  Tree maintenance and expected dictionary costs need separate analysis.

**Citation checks.** The [VII.A introduction](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex#L135-L160)
supports the complete prime-chain setting. The retention and counting
arguments need their own proofs. In tensor v2 p. 6, reference 13 uses
[Stacks Lemma 10.23.1(1)](https://stacks.math.columbia.edu/tag/00HN)
on the class of 1 in the integers modulo the route ideal. Vanishing at
every prime gives global vanishing. The route generators are proved in
the paper. Fifteen entries in nine current editions lacked verified
reference status. This includes the Stacks citation. Resolver failures
alone do not establish fabrication. Full primary-source review is pending.

## Lean audit

The [root project](../lean/README.md) and [geometry project](../geometry/README.md)
pin Lean 4.34.0. The latter pins Mathlib at
`5ed2965256430c3649e86755f9576b54eca72435`. The real section inequality
is now local. [submodular](../geometry/Persistence/Geometry.lean#L338)
uses fullness of both subspaces and discreteness. A primitive projected
generator realizes each increment, and projecting past the larger span
can only shorten it. Induction from the intersection allows skew spans.
The [older comparison](lean-lattice-coverage.md#real-section-update)
with orthogonal sections is historical.

[PersistenceAudit.lean](../ci/PersistenceAudit.lean) checks module origin,
transitive axioms against `propext`, `Classical.choice` and `Quot.sound`,
and local declaration safety with a compiler-companion exception.
The [#414 job](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53275279201/job/164985185204)
at `1a2e49c8` had identical audit and replay sequences for 14 root and
197 geometry modules and both expected negative diagnostics. A source
import walk found all eleven root modules used by geometry covered by
the root audit. Recheck that inclusion when imports change. Each package
selects local files separately. QC-19 concerns the shell step after audit.
This review adds no Lean theorem.

- [rho_minimum](../geometry/Persistence/FirstLossAttainment.lean#L69)
  proves attainment from rank two on. Its prime endpoint still requires
  `n * rho n < log₂ p`. [full_minimum](../geometry/Persistence/FirstLossConditioning.lean#L260)
  proves the reverse comparison below the infimum with the index cutoff
  and full lists on selected incident sides in ranks above two. CCXXX §8
  still needs a simultaneous comparison when lines are missing.
- [geometric_alternative_eventually](../geometry/Persistence/FirstLossInterval.lean#L114)
  retains the `higherMinimum` disjunct. The scalar estimate alone cannot
  exclude it in §9. General minimizer classification, effective shape
  chambers in CCXXIX §8 and general finite quotient histories remain open.
  See the [arithmetic](arithmetic-verification.md) and
  [extremal](extremal-verification.md) matrices for restricted results.
- [verify_sound](../geometry/Persistence/ProbabilityCertificate.lean#L65)
  requires an exact geometric profile and a binding to the input. Python
  `verify()` recomputes from stored quotients. Supplied stages and prime
  add input comparisons. Shared computation needs an independent
  reference such as QC-23. [refine_small_sections](../src/lattice_filtration_equations/persistent_sections.py)
  requires a unimodular adapted basis in the new lattice, gaps at most
  three and total rank at most eight. Search budget exhaustion remains
  inconclusive. The old-to-new identification is separate.

## Handoff

Local checks used Python 3.12.16, SymPy 1.14.0, mpmath 1.3.0 and
`python-category-equations` at `77fe468c8b05159eb74de25540d649afc9f26395`.
Dependency preflight passed. The baseline sample had 125 tests plus 34
under `-O`, chapter doctests and byte comparisons of root-tower and
observable output. With the new probability test, 126 targeted tests,
35 optimized-mode tests and the changed-page doctests passed.
No dependency or CI policy changes. Use the per-PR
Tests jobs for Python 3.10, the complete suite and fresh kernel replay.
Historical logs do not establish results on a new head.

**Continue in order.** Refresh main and open PRs. Verify the exact heads
for QC-18 through QC-23 before treating proposals as resolved. Reproduce
QC-24 with an in-tree scalar and fix the matrix boundary. Add a negative
control for QC-25 using a copy of the archived data. Correct QC-26.
For the next proof milestone, compare one optimized probability component
with the exhaustive reference, retaining a common history on both incident
sides and proving the extra cubic implication separately. Keep the
remaining geometric gaps explicit. Preserve prior releases and archives.
