# Third quality control review

**2 January 2027 · [Initial review at fbe4d28](https://github.com/kummahiih/python-lattice-filtration-equations/commit/fbe4d28da157505471fe0ec7e05d4e180f141c05) · [Continuation at a806b4a](https://github.com/kummahiih/python-lattice-filtration-equations/commit/a806b4a9ee02c40dbe52c4afb2158ded35be730f)**

[Findings](#findings) · [Publication inventory](#publication-inventory) · [Mathematical checks](#mathematical-checks) · [Sources](#primary-sources-behind-the-15-unresolved-entries) · [Lean audit](#lean-audit) · [CI timings](#parallel-lean-verification) · [Handoff](#handoff)

**Four confirmed P1 defects across both passes.** Main now rejects the
altered graph and quotient evidence and checks that the persistence
replay list survived parsing. The new [filter finding](#qc-27) can turn
a lattice index of 256 into zero. The sampled proofs, journal records and
finite replays yielded no confirmed P0 error or reason to revise a published
result. This assessment does not certify every theorem, citation,
implementation or experiment.

The [first review](quality-control.md) covers QC-01–11. The
[second](quality-control-followup.md) records the fixes for QC-12–17
in PRs #338–#343. QC-18–26 were first recorded at `fbe4d28` after #414.
Main still pointed there at the start of this continuation. Each PR below
passed its Lean and both Python jobs at the listed head, then merged in
order. The run links refer to the PRs, independently of later push runs.

| PR | Tested head | Merged commit | Result on main |
| --- | --- | --- | --- |
| [#415](https://github.com/kummahiih/python-lattice-filtration-equations/pull/415) | [f193626](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53279829909) | `ec289b9` | QC-18 graph replay |
| [#416](https://github.com/kummahiih/python-lattice-filtration-equations/pull/416) | [3c03a57](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53279977602) | `534106c` | QC-19 replay manifest |
| [#417](https://github.com/kummahiih/python-lattice-filtration-equations/pull/417) | [575536e](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53280229557) | `ad7c89c` | QC-20 quotient arithmetic |
| [#418](https://github.com/kummahiih/python-lattice-filtration-equations/pull/418) | [b0c8928](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53280679650) | `26e197d` | QC-21–22 edition provenance |
| [#419](https://github.com/kummahiih/python-lattice-filtration-equations/pull/419) | [f489182](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53281990308) | `a806b4a` | QC-23 independent comparison and this review |

The new proposals are independent branches from `a806b4a`. Status here
is a snapshot. Check the linked PRs for later edits and results.

## Findings

| ID | Priority | Risk | Correction or next action |
| --- | --- | --- | --- |
| [QC-18](#qc-18) | P1 | False graph evidence | [#415](https://github.com/kummahiih/python-lattice-filtration-equations/pull/415) merged |
| [QC-19](#qc-19) | P1 | Successful audit driver with zero replays | [#416](https://github.com/kummahiih/python-lattice-filtration-equations/pull/416) merged |
| [QC-20](#qc-20) | P1 | False canonicality and inexact dual | [#417](https://github.com/kummahiih/python-lattice-filtration-equations/pull/417) merged |
| [QC-21](#qc-21) | P2 | Wrong tensor manuscript | [#418](https://github.com/kummahiih/python-lattice-filtration-equations/pull/418) merged |
| [QC-22](#qc-22) | P3 | Stale word-lattice edition | [#418](https://github.com/kummahiih/python-lattice-filtration-equations/pull/418) merged |
| [QC-23](#qc-23) | P2 | Ambiguous probability comparison target | [#419][review] merged, [#422][proof] proposes a partial proof |
| [QC-24](#qc-24) | P2 | Exact pruning input fails conversion | [#420][pruning] open |
| [QC-25](#qc-25) | P2 | Pruning comparison can change unnoticed | [#423][evidence] open |
| [QC-26](#qc-26) | P3 | Obsolete theorem locator | [#423][evidence] open |
| [QC-27](#qc-27) | P1 | Filter cascade indices collapse to zero | [Correction proposed][filters] |

[review]: https://github.com/kummahiih/python-lattice-filtration-equations/pull/419
[pruning]: https://github.com/kummahiih/python-lattice-filtration-equations/pull/420
[parallel]: https://github.com/kummahiih/python-lattice-filtration-equations/pull/421
[proof]: https://github.com/kummahiih/python-lattice-filtration-equations/pull/422
[evidence]: https://github.com/kummahiih/python-lattice-filtration-equations/pull/423
[filters]: https://github.com/kummahiih/python-lattice-filtration-equations/pulls?q=is%3Apr+head%3Aqc3%2Fblock-rationals-review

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
definitions on paper. The initial enumeration did not run Lean.

**Continuation.** [#422][proof] derives joint endpoint compression in
Lean. Its independent rank-seven regression weighs all 1,260 deletion
words and both plane flags at primes 2 and 3. At prime 2 the reference
gives 19/2205 and 17/735. Making the two sides of the middle plane
independent preserves both marginals but reduces the lower endpoint
to 11/2205. The first vulnerable run has equal bounds, the second has
certified cutoffs. The whole profile has unequal bounds and still
certifies cubic attainment in Python. Relaxing the first mean tie
removes this certificate. General assembly remains open.

### QC-24

[neural_pruning._matrix](../src/lattice_filtration_equations/neural_pruning.py)
accepts a fraction but forwards its fixed-width components to SymPy.
On Python 3.12.16 with SymPy 1.14.0 and NumPy 2.3.5, set
`q = Fraction(np.int8(127), np.int8(13))` and call
`refit([[q]], [[1]], [0])`. The conversion raises a PythonMPQ `TypeError`.
The native fraction gives the required squared error 16129/169, since no
regressor survives. [#420][pruning] applies `native_rational`
after validation and before constructing `ImmutableMatrix`. The test
provides non-native numerator and denominator via SymPy integers.
It reproduced the exception, then passed for both weights and moments,
including `plan` and `compare`. The original NumPy example now returns
16129/169. Float, string and Boolean rejection remain. The Walsh fixture
already converted components explicitly. No effect on archived data found.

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
prints the wins but checks reachability. An independent
change to grouped rank 11, setting the first flag fit's regularized loss
to 61 and recomputing its mean, also passed all seven tests. This removes
one of the four reported wins on p. 11.

[#423][evidence] checks all seven scalar and eight grouped rows from
pp. 11–12, including the original model, using the printed precision.
It checks both scalar logit errors, other rankings and the paired
summaries. The wins are rank four for the scalar fit and rank eleven
in grouped fits 1, 2, 3 and 5. Directly extending all nested sequences
by mask inclusion leaves exactly the score path for each fit. All five
corruption controls rejected the altered evidence. All nine tests passed
normally and with `-O`.

The journal PDF and verified [child snapshot](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58/publication)
match SHA-256 `14dc87e3136bec0cf1003b0561de23cf71a7cca262113a445efe220f6efff1d4`.
Both data files match the published ZIP byte for byte. This verifies
stored measurements only. No new inference or recalculation of
per-image standard errors was performed. No edition change indicated.

### QC-26

**F · Editorial.** The [experiment guide](../paper/neural-pruning/README.md#L144)
and [diagnostic](../paper/neural-pruning/experiment.py#L189) call the
conditional transfer bound Theorem 4. In pruning v1 the bound is Theorem 6
on p. 8. Proposition 4 on p. 6 concerns opposite decisions. [#423][evidence]
corrects both references. Checked the heading and discussion on p. 11.
The chapter's Theorem 4 concerns sharp persistence and keeps its local
number. The archived diagnostic remains as published. The number drift affects
navigation only. No measurement, proof or edition change is needed.

### QC-27

**P1 · Incorrect digital filter arithmetic at a806b4a.**
[Filter equations §4.2](filter-equations.md#42-the-arithmetic-cost-of-an-exchange)
counts integral state histories and integral output histories. With
`q = Fraction(Ratio(0))` from the [bounded test scalar](../tests/test_native_rationals.py)
or `Fraction(np.int8(3), np.int8(4))`, both poles are 3/4.
[The index calculation](../src/lattice_filtration_equations/delay_filtration.py)
returned `(0, 0, 0)` for `cascade_indices(q, q, 2)`. All three indices are 256.

With inputs x and y the final section reads `x/16` and `(3*x + 2*y)/32`.
These are integral on exactly four pairs modulo 32. All four also make
the first section's `x/4` and `(3*x + 4*y)/16` integral. The orders agree
because the poles are equal. The quotient has size 1024/4. The regression
counts these pairs directly. With second pole 1/5 the error can
look plausible. The old code returned `(144, 36, 36)`. Enumerating
the two-tick output and intermediate-state congruences modulo 400
gave `(400, 100, 100)`. The test checks both orders.

- [feedback and unfolded](../src/lattice_filtration_equations/filter_equations.py)
  both gave the impulse response `(1, 100, 16)` at coefficient
  `Fraction(Byte(100))`. The third sample must be 10,000. Agreement between
  implementations hid the defect. At pole 3/4 the fourth power even
  produced `Fraction(81, 0)` in the impulse operator on CPython 3.12.16.
- [OnePole(5, 7).ports](../src/lattice_filtration_equations/sampled_filter.py)
  at zero input and old state `Fraction(Byte(100))` returned `(244/7, -1184/49)`
  instead of `(500/7, 2400/49)`.
- [Block observations](../src/lattice_filtration_equations/block_characters.py)
  and [input and state columns](../src/lattice_filtration_equations/block_equations.py)
  failed conversion as in QC-24. One observation of 127/13 accepts
  precisely multiples of 13. A unit feedthrough plus an equal initial
  state gives 254/13.

These later readers retained foreign components through `Fraction(value)`
or handed them directly to SymPy. The [proposed correction][filters]
normalizes them after domain validation, before arithmetic or matrix
construction. It preserves the integer-only sample domain. Four failures
and one exception reproduced before the change. All eight rational tests
then passed normally and with `-O`. Another 91 related tests passed
on Python 3.12.16 and a wider set of 106 on Python 3.10.22.
The NumPy examples passed separately. Thirteen example transcripts from
`filter_arrows` through `tensor_filters` matched main byte for byte.
No dependency or permanent archive changed.

**Publication impact.** [Tensor v2, pp. 7–8](https://certxiv.org/pdf/certxiv:2612.00183v2.pdf#page=7)
uses rational register transport during a stopped clock. The local
argument orders the odds by valuation. An inverted pair has a locally
integral exchange ratio. The reverse route on the same compatible states
retraces checked coordinates, without asserting an integral inverse on
the whole grid. That argument neither uses a bounded machine product
nor promises future sample integrality. No correction to the theorem
or new edition is indicated.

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
- **Pruning v1, Proposition 4, p. 6.** Rebuilt the five-row design
  and solved the normal equations for both signs and all 16 deletion
  masks, checking orthogonal residuals independently of the library.
  The two column subtractions are unimodular and leave orthogonal
  columns of squared lengths 1, 3, 2, 4. The integral-minor argument
  above bounds the squared volume from below by the rank factorial.
  The marked order 1, 3, 2, 4 attains it at every rank. Testing each
  mask at all five printed prices gave a unique winning prefix at each
  price. The singleton losses stay at 2/3, 12/7, 2, 4. At rank two,
  deleting 1 and 2 costs 50/21 in both layers. Deleting 1 and 3
  instead costs 2 or 6. Thus even complete exposure and all singleton
  scores leave the sign of the improvement undetermined.
- **Pruning v1, Theorem 5.** Forward and backward reachability at a
  flag prefix let the two paths splice there. Every safe selector must
  choose score when the flag is unreachable. The feasible best path
  therefore minimizes loss at every rank among safe two-order paths.
  [NeuralReach.optimal](../lean/LatticeFiltration/NeuralReach.lean#L151)
  does not optimize over all masks. Replayed 7,199 order and comparison
  cases and six stored fits. QC-25 separates local and logit objectives.
- **Pruning v1, Theorem 6, p. 8.** The comparison of squared norms
  must hold for every coefficient difference. Apply its upper bound to
  each output row of the calibration guard with discarded weights
  extended by zero. Apply its positive lower bound to the rival rows.
  Sum, use calibration optimality for the score mask, then use safety
  of the guard on the calibration design. The resulting factor is the
  ratio of the two bounds. This gives no guarantee on classification
  accuracy. The ratios on p. 11 are estimates.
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
arguments need their own proofs.

### Primary sources behind the 15 unresolved entries

The 13 live edition-evidence records on 2 January still showed 15
unresolved references across nine articles. Each affected journal PDF
matched its edition SHA-256. All 15 sources were identifiable. The
registry status has not changed. The checks below address the cited uses.
This sample gave no reason to revise
a mathematical conclusion or issue a new edition.

- [Pruning v1](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf#page=10), p. 10 [12].
  The [model card](https://github.com/onnx/models/blob/c5cae0f1942c8d7727372c7b1f6b485aa39e4421/validated/vision/classification/mnist/README.md)
  identifies the CNTK model, opset 8, normalization by 255 and
  pre-softmax scores. The model and sample archive match both pinned
  hashes. The card's 1.1% top-1 error agrees with 9,890 correct out of
  10,000. No new inference was run.
- [Forced stages v1](https://certxiv.org/pdf/certxiv:2612.00231v1.pdf#page=22),
  pp. 9, 22 [15]. The [pinned question](https://github.com/kummahiih/python-lattice-filtration-equations/blob/91226e2165110ad7945568136cae53ff6b561b70/doc/continuation-prompt.md#L16-L21)
  concerns all compatible finite-index lattices. The [reflection argument](https://github.com/kummahiih/python-lattice-filtration-equations/blob/91226e2165110ad7945568136cae53ff6b561b70/doc/structural-recovery.md#L420-L428)
  forces a coordinate span. Restrict a strictly exposing price to
  coordinate sections to see why only a coordinate vertex can qualify.
- [Coordinate excess v2](https://certxiv.org/pdf/certxiv:2612.00225v2.pdf#page=12),
  p. 12 [6]. The [Finna record](https://www.finna.fi/Record/oy.9911728373906252)
  confirms Rikula's Finnish master's thesis, Oulu, 2012. The passage
  concerns motivation only. The catalogue supplies no online thesis text.
- [Selected rank v2](https://certxiv.org/pdf/certxiv:2612.00210v2.pdf#page=12),
  p. 12 [2,3]. Git blobs match the identifiers on p. 19.
  [Brox §4, (4.1)–(4.2)](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-mathematical-extraction-2026-11-26.md#L290-L428)
  retains completion cost and the signed missing-rank term.
  [His partial-rank note, §§1, 3](https://github.com/JoseBrox/GRH_distillation/blob/16b62f13bdcc8694919d9224530a5400df5fe7b6/notes/lsernau-partial-rank-comparison.md)
  needs a common injective form on the span, integral mixed pairing
  and a ratio-height estimate. Full determinant identities alone do not
  provide those data.
- Same edition, p. 12 [5]. In the 24 December source,
  [Nelson 5.4.3](https://github.com/ultronozm/grh-workbook/blob/a1831a8da0e4ab10bd739b91d4dff671fd9dfe1a/20261125T000000--slope-method__workbook.tex#L340-L345)
  ([227E](https://ultronozm.github.io/grh-workbook/tag/227E.html), sheet 5 p. 8)
  gives $0\le c+2\delta$ for independent images in his lattice datum.
  [Problem 42.1.4](https://github.com/ultronozm/grh-workbook/blob/a1831a8da0e4ab10bd739b91d4dff671fd9dfe1a/20261126T031100--theorem-c-and-the-main-inequality__workbook.tex#L130-L139)
  keeps the deficit term. The [next hint](https://github.com/ultronozm/grh-workbook/blob/a1831a8da0e4ab10bd739b91d4dff671fd9dfe1a/20261126T031100--theorem-c-and-the-main-inequality__workbook.tex#L244)
  uses positive main height and at least half the target rank. On
  p. 1 [8], [Rozsavolgyi with Claude, v5.26 §6, Workshop 5](https://aleph1.fr/maths/rh-grh/synthese_en.html)
  drops $H+F\ge0$ in its numerical counterexample. At ranks 1 and 2,
  $H=-10$, $c=-20$, $\delta=0$, the corrected volume is negative.
  This example cannot refute Theorem 1, which requires nonnegativity.
- [Tensor v2](https://certxiv.org/pdf/certxiv:2612.00183v2.pdf#page=6),
  p. 6 [13]. [Stacks 10.23.1(1)](https://stacks.math.columbia.edu/tag/00HN)
  tests vanishing of one module element at every maximal ideal.
  Here the element is the class of 1 in the integers modulo the route
  ideal. Theorem 5 derives its generators separately.
- [Words v3](https://certxiv.org/pdf/certxiv:2612.00054v3.pdf#page=8),
  pp. 4, 8–9 [6–9]. [XXII §2](https://github.com/kummahiih/python-lattice-filtration-equations/blob/18c7b6448d0f23710b1cfba343fd1c55dce3b1e6/doc/categorical-foundations.md#L42-L71)
  fixes one connector and matched pass-through flags. Restricting to
  equal boundaries and true flags gives [CXL §1](https://github.com/kummahiih/python-lattice-filtration-equations/blob/18c7b6448d0f23710b1cfba343fd1c55dce3b1e6/doc/optional-factor-lattices.md#L12-L34).
  [CXLI §§2–4](https://github.com/kummahiih/python-lattice-filtration-equations/blob/18c7b6448d0f23710b1cfba343fd1c55dce3b1e6/doc/simon-congruence.md#L40-L199)
  requires named supports with both Grams. The [two scans](https://github.com/kummahiih/python-lattice-filtration-equations/blob/18c7b6448d0f23710b1cfba343fd1c55dce3b1e6/src/lattice_filtration_equations/optional_factor_examples.py#L116-L133)
  first materialize a tuple. The online module at the same revision
  matches the [earlier replay copy](https://github.com/kummahiih/online-word-lattice-verification/blob/da1286352aacd66cb896fe2a86dc48ab40957958/online_word_lattice.py) byte for byte.
- [Mean square v3](https://certxiv.org/pdf/certxiv:2612.00135v3.pdf#page=1),
  p. 1 [11]. [CXCII §§2, 4, 6](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md)
  gives the two independent walkers on the unpruned graph, the limiting
  transform and the leading jump count. The later finite-graph rate
  needs its own argument.
- [Dyadic roots v2](https://certxiv.org/pdf/certxiv:2612.00136v2.pdf#page=16),
  pp. 1, 16 [5]. [Ramanujan §2, (2.3), (2.6)](https://ramanujan.sirinudi.org/Volumes/published/ram21.pdf#page=2)
  sums the primitive-root sums over divisors. Pairing complex conjugates
  recovers the cosine convention. Subtract the identities at consecutive
  powers of two to obtain the signed jumps.
- [Quantum supports v4](https://certxiv.org/pdf/certxiv:2612.00131v4.pdf#page=8),
  Theorem 4, p. 8 [7]. [Conrad §3 p. 2 n. 1](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf#page=2)
  states the primitive-root basis criterion over the rationals. For prime
  $q\ge7$, $T$ is the product of primes from 5 up to but excluding $q$.
  Both $T$ and $3T$ are squarefree. The paper also supplies the spanning
  argument. At three periods, after factoring out the common rotation,
  each rational triple must be constant by independence of the two
  primitive cube roots. The zero frequency imposes zero row sum.

For the reused slope criterion, [Grayson pp. 612–613](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=14),
Discussion 1.27 and Corollaries 1.29–1.31, distinguish lying on the
polygon from being a vertex. Semistable successive quotients with
strictly increasing slopes give the canonical flag. A single proper
saturated stage requires its last slope strictly below the quotient's
first. Equality allows a tie on an edge. Compare coordinate excess v2
p. 12, forced stages v1 p. 9 and dyadic roots v2 p. 9.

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
The original review added no theorem. In [#422][proof], the root
`JointEndpoints.pair`, `finite_difference`, `compress` and `prerequisites`
were checked locally on Lean 4.34.0. All 14 root modules passed audit
and replay with the native evaluation control. For positive rank, the
nested kernels give exactly one first dual and last primal hit. Taking
differences of the simultaneous incidence counts recovers the joint
cell multiplicities. This preserves sums for every natural weight on
both complete histories. `Replay.pass_thresholds` applies the resulting
rows to the exhaustive reference. Its isolated Mathlib check needs the
PR run. A reduced local check is insufficient to establish that result.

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

## Parallel Lean verification

[PR #421][parallel] moves the verification commands into
[one script](https://github.com/kummahiih/python-lattice-filtration-equations/blob/fb1b334aac4f1f190a4cc6f61b449fe93ef321ec/ci/check_lean.sh).
From a clean checkout of that revision, run `ci/check_lean.sh` with
the pinned Lean toolchain. This runs both projects sequentially.
`REPLAY_JOBS=4 ci/check_lean.sh geometry` repeats the geometry job.
On smaller machines keep the default single worker.

### Baseline

Times in seconds from the successful Actions logs linked above. Wall
time spans the first timestamp of the earliest job to the last timestamp
of the latest. This includes gaps between jobs but excludes waiting
before the first runner starts. Runner minutes sum all job durations,
including both Python jobs, without billing rounding or double-counting
the separate push workflow. Lean time spans the first Lean job through
the final Lean check. Step times use adjacent step or phase markers.
Individual medians need not sum to the median total.

| PR | Wall | Lean | Python 3.10 | Python 3.12 | Geometry | Geometry replay | Runner min |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| #415 | 1048 | 1048 | 770 | 447 | 857 | 560 | 37.74 |
| #416 | 1754 | 1754 | 533 | 691 | 1510 | 1159 | 49.62 |
| #417 | 1586 | 1586 | 770 | 686 | 1357 | 1010 | 50.70 |
| #418 | 1794 | 1794 | 433 | 522 | 1527 | 1101 | 45.83 |
| #419 | 999 | 989 | 766 | 462 | 814 | 534 | 36.95 |
| **Median** | **1586** | **1586** | **766** | **522** | **1357** | **1010** | **45.83** |

The serial Lean job was the longest job in each run. Its phases had the following median durations.

- Checkout and setup 3 s, Elan 0.65 s. The first Lake command installed
  Lean in about 12.5 s. Root compilation took another 122 s. Lake
  overlapped compilation within the project. On #419 the `Switches`,
  `NeuralGap` and `TiedRoots.Examples` builds took 17, 13 and 13 s.
- Root checks outside persistence took 72 s, including 15 s for the
  first layer proofs, 16 s for grouped pruning with its 4.8 s axiom
  audit and 6.3 s for the tied-root and observation group. Other
  families individually took under 5 s at the median. Root persistence
  took 14.8 s, including 0.16 s incremental build, 1.4 s audit,
  12.3 s replay and 0.9 s negative control.
- The same job then initialized the geometry dependencies in about 43 s,
  built the cache executable in 12.6 s, retrieved 2,957 files in 11.6 s
  and built the isolated project in 274 s. The explicit roots cost
  another 1.65 s incrementally. The audit took 4.1 s, serial replay
  1,010 s and the negative control 1.8 s. The three remaining root
  groups ran only after geometry. Geometry replay alone ranged from
  534 to 1,159 s.

### Design and controls

The import walk at `a806b4a` found 11 root modules used by geometry
through `PrimeFlags` and `FlagRepresentatives`. All 11 were among the
14 root persistence modules. CI uses two independent clean checkouts.
Geometry rebuilds the needed path dependency. Only that job initializes
Mathlib. A common artifact would serialize startup and require trust in
the transfer. Splitting root proof families further would duplicate
setup while leaving geometry on the critical path. Two named jobs make
their separate completion conditions explicit. No project build cache
or executable artifact crosses jobs.

The [driver](https://github.com/kummahiih/python-lattice-filtration-equations/blob/fb1b334aac4f1f190a4cc6f61b449fe93ef321ec/ci/check_persistence.sh)
preserves #416. It checks extraction, the ordered audit lines and all
roots. It rejects duplicate modules and modules without source in the
selected project. Four workers take successive residue classes of the
geometry manifest, with 50, 49, 49 and 49 targets this time. Each runs
one checker at a time. Every checker must succeed and name its target.
Every worker must exit successfully with evidence. A separate sorted
comparison matches actual replay markers to the raw audit with
multiplicity. New modules enter through the existing root imports or
geometry glob. No static shard list is needed.

The `lean` job runs even after upstream failure and requires both
success statuses and both project-specific outputs for the workflow
revision. The [driver tests](https://github.com/kummahiih/python-lattice-filtration-equations/blob/fb1b334aac4f1f190a4cc6f61b449fe93ef321ec/tests/test_persistence_replay.py)
exercise bad parsers, lost dependencies, wrong projects, invalid worker
counts, killed and unsuccessful checkers, missing, substituted, duplicate
and extra markers, skipped or cancelled jobs and stale or missing outputs.
A real local four-worker root test passed all 78 replays including the
14-module manifest, the 1,818-theorem pruning audit and the expected
native evaluation rejection.

### Measured comparison

The [#421 PR run](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53285777168)
used merge revision `79cc7a4`. Its separate
[branch push](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53285773850)
tested `fb1b334`. Each revised column represents one workflow, with the
first column giving medians for the five original PRs.

| Measure | #415–419 | #421 PR | #421 push |
| --- | ---: | ---: | ---: |
| Workflow wall, s | 1,586 | 1,082 | 581 |
| Lean span through final check, s | 1,586 | 711 | 577 |
| Longest job, s | Lean 1,586 | Python 3.10 670 | Python 3.12 526 |
| Python 3.10 / 3.12, s | 766 / 522 | 670 / 393 | 500 / 526 |
| Lean runner min | 26.44 | 15.50 | 11.68 |
| All runner min | 45.83 | 33.22 | 28.77 |
| Package setup / cache build / retrieval, s | 43 / 13 / 12 | 50 / 13 / 11 | 37 / 10 / 8 |
| Geometry compilation / replay, s | 274 / 1,010 | 278 / 283 | 211 / 191 |
| Persistence audit, root + geometry | 14 + 197 | 14 + 197 | 14 + 197 |
| Pruning audit, modules / theorems | 21 / 1,818 | 21 / 1,818 | 21 / 1,818 |
| Kernel replays, total / distinct | 275 / 273 | 275 / 273 | 275 / 273 |
| Native evaluation negative controls rejected | 2/2 | 2/2 | 2/2 |

PR wall time was 31.8% lower and total runner minutes fell
27.5% relative to the medians. Lean elapsed time fell 55% and its
runner minutes fell 41%. Four-worker geometry replay took 283 s,
compared with 534 s in the fastest serial sample. The job still spent 278 s
building geometry and 4.3 s on its audit. The 658 s geometry job
started first. Root started 434 s later, took 272 s and finished last
among the Lean builds. It spent 156 s compiling, 11.8 s auditing
pruning and 16.6 s on persistence. Both jobs required a fresh Lean
installation, 11.1 and 12.5 s respectively. The final gate waited
4.4 s and ran for 0.19 s. Python 3.10 started 412 s after
geometry and determined overall wall time. This run finished later than
#419 despite Lean finishing faster than in all five baselines.

For each run, take only lines starting with `Replay ` or `replaying `
after stripping timestamps from the Lean job logs. Retain the prefix
and all duplicates. Combine both projects, sort with `LC_ALL=C sort`
and use LF line endings including the last line. The 486 lines matched
all five baselines. Their SHA-256 is
`e5c9d030cbefbf11c5e92d129d77cb89ae6d3e851bd77b1dfaa76121e0871549`.

The pruning audit includes 484 private theorems. Two of its 21 modules
also occur in root persistence, giving 230 distinct audited modules.
Root still accounts for 78 replay markers. The geometry audit and
kernel replay each account for 197 modules.

These are two successful runs of one change. Runner variation and
scheduling affect the comparison. The push gate alone waited 99 s.
Four concurrent checker processes can use more memory than one.
Neither run reported a cgroup memory peak, so the change in peak usage
is unknown. Runner time measures allocation. It cannot establish CPU
savings, peak memory or long-term reliability.

## Handoff

The initial pass at `fbe4d28` ran 125 targeted tests and 34 under
`-O`, rising to 126 and 35 with the QC-23 comparison.

Local checks used Python 3.12.16, SymPy 1.14.0, mpmath 1.3.0 and
`python-category-equations` at `77fe468c8b05159eb74de25540d649afc9f26395`.
All 29 preflight queries passed. With the pinned wheels on Python
3.10.22, 56 targeted tests and 24 under `-O` passed in the combined
checkout. On Python 3.12.16, the ten standalone verifier outputs matched
across the filter change, including the archived root tower and
observable transcripts. With all five proposals combined,
1,635 unit tests and the chapter doctests passed. A clean root build
completed 255 Lake jobs, the 21-module pruning audit, 78 kernel replay
checks and the root negative control. Local checks did not include a
combined isolated geometry build. The mixed-pole checks passed in a
separate rerun after the full suite.

At the handoff [#421][parallel] passed all five jobs. Both Python
versions and the installed-package audits passed on
[#420](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53285293308),
[#422](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53285864844)
and [#423](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/53286052393)
while their Lean jobs were still running the isolated geometry checks.
The [filter branch][filters] also needs its own CI result.

**Continuation prompt.** Continue this third review in place. Refresh
main and the heads, CI and merge status of [#420][pruning],
[#421][parallel], [#422][proof], [#423][evidence] and the
[filter correction][filters]. Preserve #416. Compare several additional
parallel runs with the five baselines above, including queueing, peak
memory and exact module lists. Check whether geometry still imports only
root modules covered by the root audit. Next prove the nested-subspace
counts behind the joint table, then verify the weighted recurrence,
early returns, product assembly and each extra cubic conclusion. Retain
the 1/7 and rank-seven controls. Do not equate complete records.
Keep the unrestricted reverse comparison, eventual rank exclusion,
classification, effective chambers and general quotient histories open
until proved. Check the original thesis text if it becomes available.
Use independent PRs and preserve published editions and permanent archives.
