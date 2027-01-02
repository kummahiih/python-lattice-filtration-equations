# Prime chains and graded flag counts

[CCXXIX §5](arithmetic-persistence.md#5-counting-complete-prime-chains) · [Verification matrix](arithmetic-verification.md) · [Lean source](../lean/LatticeFiltration/PrimeFlags.lean)

## Scope after the baseline

The finite counting part of Theorem 5.1 is **fully proved in integral coordinates**. The domain is a free lattice with a chosen basis grouped by the marked flag, with arbitrary group sizes and arbitrary prime. The proof permits skew intermediate subgroups. All claims below are in `LatticeFiltration.PrimeFlags`. No distribution, basis of a random subspace, or count of hyperplanes is supplied.

The [Euclidean project](../geometry/README.md) connects these counts to all canonical stages of the ambient lattice. For marked stages only, use the blocks between the marks. They can have internal canonical vertices.

1. [Tower.lean](../geometry/Persistence/Tower.lean) lifts any chosen grade coordinates into one integral chart. It allows arbitrary skew between the lifts. [OnGrades.lean](../geometry/Persistence/OnGrades.lean) identifies every projected state on the same downward clock. The stored word is in insertion order, so its reverse describes deletions.
2. [StageLaw.lean](../geometry/Persistence/StageLaw.lean) proves both endpoint identities after restoring each original grade mean. `Profile.all_prefixes` covers every marked vertex on every state, including both ends. [MarkedLaw.lean](../geometry/Persistence/MarkedLaw.lean) partitions the actual lattice walks, proves the exact point probabilities and gives their weighted survival average. `Profile.projected` identifies the observed local lattice at each deletion time.
3. [Factorization.lean](../geometry/Persistence/Factorization.lean) fixes one chart before quantifying over the events on group walks. `Profile.independent` includes events determined by the canonical histories on each local clock. `visit` finds every such local time in the ambient history. Splicing at the guaranteed cuts gives `Profile.factorization`.

| Claim | Lean declarations | Evidence |
| --- | --- | --- |
| Original sample space and its reduction | `Intermediate`, `Index`, `Path`, `Space`, `FlagPath`, `index_image`, `chain_flag_bijection` | Intermediate subgroups contain all multiples of the modulus. Index is the length of a transversal covering the upper subgroup without duplication modulo the lower one. Image and inverse image preserve the exact index and are mutual inverses. The subspaces use addition and multiplication modulo the modulus on `Fin p`. |
| Prime steps | `cancel`, `adjoin_step`, `step_pivot` | The annihilator ideal of an element outside the lower group has positive generator dividing the prime. Every such element of the upper group generates the quotient at a step of index $p$. This single-generator characterization transfers by `index_image`. |
| Induced histories | `first_residue`, `second_residue`, `step_split`, `projected_paths`, `follows_unique`, `follows_path` | The intersection with the first piece and the image in the quotient commute with reduction. Each step changes just one grade. Suppressing repeats yields unique complete paths. |
| A fixed pair and interleaving | `first_lifts`, `second_lifts`, `path_index`, `shuffle_multiplicity` | Read a chain upwards from $pM$. Adding an A generator has a unique lift. Adding a B generator allows one choice per coset modulo the current A section. The remaining A steps count the exponent. |
| Normalization | `pair_multiplicity`, `gaussian_normalization`, `all_coordinates`, `all_blocks`, `complete_flag_count`, `gaussian_quotient` | Sum over the disjoint possibilities for the first insertion and induct from the zero group and a single coordinate. This counts all subgroup paths and their residual flags. |
| Many grades | `Schedule`, `pairs_split`, `joint_law`, `word_count`, `word_coverage`, `word_unique` | Split off one block at a time. Every increasing pair of deletions is counted once. Every path has a unique word. |
| Arbitrary internal events | `Event.restrict`, `Event.singleton`, `prescribed_flag`, `product_law`, `unrestricted_valid` | A selection consists of one event on each whole local history. Every predicate can be restricted to the valid paths and counted. A prescribed flag gives a singleton. The same Gaussian factor multiplies every tuple of local counts. |

## Reading the counts

`Coord n` has one coordinate per basis vector. `Blocks ns` takes their disjoint sum in the indicated order. `Path` starts with a fixed lower state, omits that state from the list and includes the final full lattice. `Schedule` uses zero-based block labels and records insertions, so reverse the word to obtain the chapter's deletions. The exponent `pairs` counts smaller labels **after** larger ones in insertion order. For example the insertion word $(1,0)$ has weight $p$, and its reverse has weight one.

All cardinalities use `Count`, existence of an exhaustive list without duplicates and of the asserted length. For local event counts $a_i$, ranks $n_i$, total rank $d$ and deletion word $w$, the theorems give the following exact counts in the original sample space.

| Event | Number of chains |
| --- | --- |
| All | $f_d$ |
| Local events and word $w$ | $p^{c(w)}\prod_i a_i$ |
| Word $w$ alone | $p^{c(w)}\prod_i f_{n_i}$ |
| Local events, all words | $G\prod_i a_i$ |

Here $f_d=\prod_{j=1}^d\frac{p^j-1}{p-1}$ and $G\prod_i f_{n_i}=f_d$. Dividing by the positive total gives independent uniform internal flags and the independent shuffle law. The root statements use integer counts. The geometric project also proves the corresponding rational probability identities. They leave geometric cutoff tests and the Python traversal separate.

## Weighted recurrence and recombination

The declaration `weighted_recurrence` counts all ambient subgroup histories in any selected tuple of internal events that also pass a Boolean test on the count vector at every prefix. Fixing particular internal flags allows the test to depend on their entire histories. Its result is the product of the selected counts and `wordMass`, the recurrence in [CCXXIX §5](arithmetic-persistence.md#two-exact-recurrences). The term `later` sums remaining higher grades. To see the exponent, move the last deletion of a prefix into the future list. `pairs_increment` proves that this adds precisely the number of later, larger labels. `partial_word_mass` partitions the actual chains by this last deletion. `recurrence_normalization` recovers the Gaussian multinomial with no exclusions. This validates the reference recurrence, leaving memoization, strides, the endpoint table and the specific geometric tests in [the probability code](../src/lattice_filtration_equations/probability_bounds.py) separate.

`renumber_inverse` relates the recursive coordinate representation to ordinary finite coordinate indices. `point_coverage` and `point_unique` identify each path with its uniquely determined tuple of projected histories and interleaving. Several paths may have the same data. `tuple_count` counts the paths in any event on the whole tuple, allowing arbitrary dependence. `recombine` lifts an inequality of counts for every word to the union over words in the original sample space. The [adaptive comparison](adaptive-flags.md) uses this result in `FlagRepresentatives.ambient_comparison` to count all ambient paths under its ordered incidence hypotheses.

## Precedence and obstructions

- **CCXXIX 5.3.** `Endpoints` supplies ordered-field tables for fixed internal histories. It requires monotonicity on the allowed counts, strict initial separation and the same final translation of both endpoints in every grade. `Endpoints.terminal` derives feasibility after all right drops. `Endpoints.prerequisites` constructs the least passing count. `linear_extensions` proves that the transitive closure of the prescribed edges is irreflexive and a scheduled word passes exactly when each prefix is a lower ideal. `weighted_extensions` gives the number of ambient chains. [DropEndpoints.lean](../geometry/Persistence/DropEndpoints.lean) proves the hypotheses for actual grade lattices. [Extensions.lean](../geometry/Persistence/Extensions.lean) identifies the test with survival on each ambient walk and gives the weighted survivor count for fixed internal flags.
- **CCXXIX 6.1, lower bound.** `reverse_valid`, `reverse_pairs` and `reverse_count` give the exact count $\prod_i f_{n_i}$ for the reverse deletion word. `reverse_feasible` and `reverse_lower` prove passing and the lower bound for the endpoint model above.
- **CCXXIX 6.1, complement.** At a split into ranks $n,m$, `ComplementAt` tests the actual section and projection in the original subgroup. `complement_iff` characterizes all occurrences on a complete path. They happen at ascending time $m$ exactly when all first-grade deletions precede all second-grade deletions. `complement_count` gives $f_n f_m p^{mn}$ such chains. `complement_obstruction` bounds any event known to avoid these chains. For actual Euclidean walks [MeanBounds.lean](../geometry/Persistence/MeanBounds.lean) proves that survival implies the mean tests and hence simultaneous avoidance. See the [current matrix](arithmetic-verification.md#current-results) for the separate pair bounds and equality conditions.

## Partial flags

The finite multiplicity and normalization in [CCXXIX Proposition 9.1](arithmetic-persistence.md#9-other-arithmetic-paths) are **fully proved in integral coordinates**. Zero local drops are allowed. A `GradedPath` uses actual indices equal to the corresponding powers of $p$.

- `refine_step` obtains a prime step inside any positive drop. `partial_lifts` counts all ambient extensions with two prescribed new grades. Enlarge the first section, then refine only the second jump. At every refinement the intermediate lift inside the final subgroup is unique by `slice_unique`. This avoids counting all refinements as independent lifts.
- `Allocation` stores the internal partial paths with the same number of times. `allocated_path` recovers the actual ambient indices for any realization. `allocation_exists` constructs the internal data for every ambient path by projection.
- `allocation_multiplicity` counts all ambient paths over any such data. Read from bottom to top, `offDiagonal` counts each insertion against all strictly later insertions of smaller grade. In deletion order this is the exponent $\sum_t\sum_{i\lt j}a_{ti}(d_{tj}-a_{tj})$ in the chapter. Simultaneous insertions do not contribute.
- `small_step_count` partitions the nonzero cosets of an interval by the first intermediate subgroup they generate. `segment_count` counts refinements for arbitrary endpoints. `intermediate_count` cuts these refinements at any rank. `partial_normalization` gives the unconditional Gaussian multinomial for all ambient paths with prescribed jumps summing to the rank.

[PartialWalkTuple.lean](../geometry/Persistence/PartialWalkTuple.lean) now transports these counts to actual Euclidean walks. `Profile.prescribed_paths` counts lifts with and without the selected-time tests on the same tuple. `partial_drops` uses deletion order. These theorems do not give independent internal schedules for a general finite quotient.

## Replay

From the repository root run

```bash
lake build LatticeFiltration.PrimeFlags
lake env leanchecker -v LatticeFiltration.PrimeFlags
bash ci/check_persistence.sh root
```

The module imports `HermiteClassification` for `least_positive` and `divides_member` in the annihilator argument. No package dependency was added.
