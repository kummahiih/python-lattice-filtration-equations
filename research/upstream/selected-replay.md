# Replaying the selected-rank comparison

Use [the two editions](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
at `72fead102f663d5c7a407964a13dc0cf9d977207`, with Lean 4.35.0 and
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Each edition has
its own Lake project. Run the following from the root of this repository,
with `GRH` set to an absolute path to the checkout.

## Full checks in the verification project

**29 December 2026.** Both editions built through `Main` with the new
comparison. A third job checked the stronger selection argument on
the original readable dependencies. The [build log](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/results/full.txt)
records the modules replayed and the declarations checked in each job.

| Passing job | Verification source | What Lean checked |
| --- | --- | --- |
| [Readable replacement](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52420306473/job/162154278021) | [Patch at `e38634f`](https://github.com/kummahiih/grh-lean-selected-rank/blob/e38634f2af87e9525de9690fab08334c81bb32b2/upstream-patches/readable.patch) | The proof of `New.star_inequality` omits the [seven sign lemmas](../../doc/gram-floor.md#which-estimates-disappear). The build checked nine axiom reports, including the five public conclusions. |
| [Compact replacement](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52396594894/job/162074225789) | [Patch at `60678d2`](https://github.com/kummahiih/grh-lean-selected-rank/blob/60678d248a979b33d2c01153b40fb407c83b4549/upstream-patches/compact.patch) | The proof of `star_inequality` omits `Data.abs_mainHeight_add_remainder_le`. The build checked eleven axiom reports, including the five public conclusions. |
| [Readable Poincaré application](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52396594894/job/162074226312) | [Application at `60678d2`](https://github.com/kummahiih/grh-lean-selected-rank/blob/60678d248a979b33d2c01153b40fb407c83b4549/proofs/Poincare.lean) | The separate proof of `New.Data.selected_inequality` uses the actual normalized maps and leaves the original final proof in place. The job checked six axiom reports. |

The [first readable replacement](https://github.com/kummahiih/grh-lean-selected-rank/actions/runs/52396594894/job/162074226229)
stopped at the proof that twist one is allowed. The revised proof unfolds
`TameChar.normQ`. This is the build listed as pending on page 13 of
[published v2](https://certxiv.org/abs/certxiv:2612.00210v2). The
[updated manuscript](../../paper/selected-rank/README.md) records its success.
The [journal replay](https://certxiv.org/objects/verifications/job-dc9a3823da0c/RY7567ZNGNL3IR75FYW5UBJFMB/report.json)
checked 13 default declarations separately.

To reproduce the three builds, use the [verification instructions](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/README.md#full-upstream-checks).
The scripts below describe the earlier experiments in this repository.
The inputs differ. For example, the verified compact proof uses
[`CompactIndex.lean`](https://github.com/kummahiih/grh-lean-selected-rank/blob/60678d248a979b33d2c01153b40fb407c83b4549/proofs/CompactIndex.lean),
and the verified application qualifies [`Matrix.fromBlocks`](https://github.com/kummahiih/grh-lean-selected-rank/blob/60678d248a979b33d2c01153b40fb407c83b4549/proofs/RelativeIndex.lean#L20)
where the [local source](RelativeIndex.lean#L20) uses `fromBlocks`.

## Small checks

```bash
(cd "$GRH/grh" && lake exe cache get)
(cd "$GRH/grh-compact" && lake exe cache get)
bash research/upstream/check-relative.sh "$GRH/grh"
bash research/upstream/check-compact.sh "$GRH/grh-compact"
```

[SelectedRank.lean](SelectedRank.lean) proves the real scalar bound with
a completion cost and a corollary for the original rank and index estimates.
In `finish`, the dimension is positive, the rank is at least half the
dimension and the index is bounded by the dimension times a price. The
scale comparison and both determinant bounds are hypotheses. The only
import is a Mathlib module.

[The readable replay](check-relative.sh) checks the selection statements
and a conditional version of [Untwisted.lean](Untwisted.lean). It takes
the finite height bound, product formula, conjugate bound and empty
extension as explicit arguments. [The compact replay](check-compact.sh)
checks a conditional version of [CompactFloor.lean](CompactFloor.lean).
It extracts the definitions of the embedding pairs and heights, reproduces
the relevant classical equality priorities, and takes the signature of
`one_determinant` and the implication `HeightLe c 1 → 0 ≤ c` as arguments.
The proof restricts the map to the span, uses a singleton twist type,
checks the zero height of the scalar one and cancels a nonzero volume
against itself. The index matrices over the complex numbers, integral
pairings and absolute bounds for the conjugates of the Gram determinant
are inputs. The arithmetic construction of these inputs remains separate.

Both scripts use temporary modules and invoke `leanchecker` and
`#print axioms`. Inspect the statements as well as the axiom lists.
A theorem with explicit assumptions can pass an axiom check while its
application still requires substantial work.

## Full imports and downstream experiments

```bash
bash research/upstream/check-full.sh "$GRH/grh" --application
work=$(mktemp -d)
bash research/upstream/check-star.sh "$GRH" grh "$work/readable" --build
bash research/upstream/check-star.sh "$GRH" grh-compact "$work/compact" --build
```

[The full replay](check-full.sh) uses the readable edition with unmodified
imports. Its second stage tries [Poincare.lean](Poincare.lean), the
stronger selection route. It does not replace the original comparison.

[The replacement experiment](check-star.sh) creates a fresh source tree
from the pinned Git object in each invocation. Omitting `--build` performs
only the source transformation and name search. The edits keep the
upstream theorem statements, family choices, index estimates and Theorem C.
The readable version imports the generic twisted lattice directly in
the proof of the extra Gram bound, bypassing the selection module, and
removes seven lemmas while retaining `jetSize_mem_Icc`. The compact
version removes `abs_mainHeight_add_remainder_le` and includes its own
specialization to integral rows. With `--build`, each invocation additionally
fetches the Mathlib cache, builds the modified edition from scratch and
prints the axioms of the replaced theorem and the five downstream results.
The upstream build guidance recommends 24 GB of memory. Use separate
destinations and allow space for two complete projects.

Only a successful build of the respective edited tree tests downstream
compatibility. A textual search cannot rule out effects through tactics
or typeclass inference.

## Results on 28 December 2026

See the [command and output excerpts](selected-run.txt).

The [local project](../../lean/README.md#ccxxv--selected-rank-and-sign-kernels)
uses Lean 4.34.0. Its `lake build` completed all 229 jobs.
`leanchecker` replayed `LatticeFiltration.GramFloor` and
`LatticeFiltration.SharedObstructions`. The two new rational results
`weighted_completion` and `weighted_budget` had just the standard
three axioms listed below.

| Lean 4.35.0 check | Outcome | Scope |
| --- | --- | --- |
| `check-relative.sh` | Passed | Kernel replay of the selection module and the readable deduction with four explicit premises. |
| `check-compact.sh` | Passed | Kernel replay of both real scalar results and the compact deduction with two explicit height premises. |
| `check-full.sh …/grh --application` | Timed out after 1,000 seconds | Lake reached 9056 of 9157 jobs on the first imports. The last module reported was `Lib.General.Algebra.AdicCompletion`. The full readable replay and the application stage were never reached. |
| `check-star.sh` without `--build` | Both source transformations passed | No remaining explicit references to the removed names in the edited Lean sources. |
| Edited readable `lake build New.Reduction.MainInequality` | Timed out after 115 seconds | Built `New.SelectedRank`. The modified comparison was not checked. |
| Edited compact `lake build New.Main` | Timed out after 180 seconds | Built `New.SelectedRank`. The modified comparison was not checked. |

The two short edited builds used prepared dependency caches and
targeted the modified modules directly. The `--build` commands above
describe how to go further through the final statements. The time
limits describe this run only. Neither local experiment reached the
downstream results on 28 December.

All reported declarations in the successful reduced checks depended
only on `propext`, `Classical.choice` and `Quot.sound`. The readable
reports covered `conditional_floor`, `IndexLe.extend`, `select`,
`select_of_spread`, `select_images`, `reserve_average`,
`compare_at_rank`, `log_price`, `compare_images` and `round_loss`
in `New.TwistedLattice`. The compact check reported
`compact_selected_floor`, `SelectedRank.completion` and
`SelectedRank.finish`. Neither the improved fixed-parameter count
nor the earlier stopping application is covered by these reports.
