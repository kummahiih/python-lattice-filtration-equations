# Matrix representatives for CCXXX §6

[Chapter CCXXX §6](extremal-persistence.md#6-a-uniform-comparison-by-changing-the-random-flag) · [Verification matrix](extremal-verification.md) · [CCXXIX §5](arithmetic-persistence.md#5-counting-complete-prime-chains)

The probability argument below proves an **incidence comparison** on chains of subgroups with index $p$ at every step in any finite collection of grades. The input consists of nonzero witnesses and simultaneous adaptation of any four partial sums or annihilators in a grade. The proof constructs a common coordinate system for the coupling. It does not need a common adapted basis of the whole family. The [geometric proof](extremal-verification.md#probability-comparison) derives the incidence hypotheses from the arithmetic cutoff. The tests specify which pairs of local times to check as a function of the deletion word. The comparison permits arbitrary ranks, interleavings and repeated tests on either side of one grade.

## What is compared

The main result is `LatticeFiltration.FlagRepresentatives.Ordering.four_comparison` in [FlagRepresentatives.lean](../lean/LatticeFiltration/FlagRepresentatives.lean). Its specialization `Ordering.prefix_comparison` takes any selection of adjacent cuts and uses the two counts in every prefix of the same deletion word. It counts the original embedded subgroup paths between the ambient coordinate lattice and its multiple by a prime. At each fixed word, `Ordering.incidence_chains` compares the uniform counts of tuples of chains within the grades. The [prime flag law](prime-flags.md) supplies the multiplicity of each tuple and `PrimeFlags.recombine` sums over all words. The reversal converts ascending lifts to descending deletions. For a test on two grades, a failure means that the annihilator of the left residual space contains a dual witness and the right residual space contains a primal witness. The coordinate test looks for a coordinate vector on each side. The theorem proves that at most as many ambient paths avoid all coordinate failures as avoid all witness failures.

[AdaptiveFlags.lean](../lean/LatticeFiltration/AdaptiveFlags.lean) works in the namespace `LatticeFiltration.AdaptiveFlags`. Its finite-field arguments use functions on `Fin n` with the coordinate dot product and specialize to `Fin p` with modular arithmetic. A matrix `GL` stores its action and contragredient as surjections preserving the pairing. `GL.linear`, `GL.injective` and `GL.ext` derive linearity, injectivity and uniqueness of the contragredient. `GL.flip` interchanges them.

The following intermediate conditions are inputs of `mod_comparison` and `chain_comparison`. The final proof derives them in `Ordering.two_sided_order`.

- A `Slot` assigns a nonempty family of slices to a pivot $i$. Every vector of a slice has coordinate $i$ equal to one. Any two slices at that pivot intersect. By `Assigned`, each original witness contains at least one of the slices. The witness need not be a line.
- `Triangular` orders the pivots, last column first. Every later slice vanishes at the pivots already processed. The primal and dual orders can differ.
- In `Compatible`, every dual slice vector annihilates each primal correction $v-e_i$, and each primal pivot vector annihilates every dual correction. These are explicit scalar equalities. There is no assumption about probabilities, outcomes, matrix invertibility after the change or containment of transformed failures.

## Proof dependencies

| Claim | Lean declarations | Argument |
| --- | --- | --- |
| Why the baseline list inequality is insufficient | `collapse`, `reindexed`, `Change.perm` | On two equal weights the constant map can take the success mass from one to zero. A two-sided inverse induces a permutation of any exhaustive list without repetitions. The strengthened inequality uses the original list on both sides. |
| Adaptive choice and inversion | `Slot.exists_best`, `Slot.pick_hit`, `Slot.pick_step`, `Slot.step_cancel` | Choose a slice whose pairwise differences are killed through a longest prefix. A shared point transfers every required hit. The shear leaves differences at that pivot fixed, so the very same choice including ties can be made in decoding. |
| Genuine matrix change | `shear`, `Slot.pivot`, `sweep_hit` | Right multiply by $I+(v-e_i)e_i^t$ and update the inverse transpose. The inverse uses the negative correction. Other pivot columns stay fixed. |
| Simultaneous containment | `suffix_iff`, `sweep_fixedDual`, `couple`, `simultaneous`, `covers_history` | The annihilator is a suffix kernel for the inverse transpose. The first change fixes the tested dual vectors. The second fixes the primal pivot vectors already obtained. The two implications hold for every time on the same pair of matrices. |
| Uniformity | `flag_translate`, `uniform_flags`, `equal_fibers`, `lift_count`, `flag_comparison`, `mod_comparison` | Right translation identifies any two fibers of the kernel-flag map. Their common positive multiplicity cancels from the count. The adaptive bijection acts on representatives and need not descend to a map on flags. |
| Actual chains | `FlagRepresentatives.kernel_index`, `move_pivot`, `adapted`, `same_flag`, `read_matrix`, `observer_bijective`, `chain_comparison` | Construct coset representatives for each row drop. Conversely, use a row exchange and a shear to fit the next subspace, preserving all deeper kernels. Apply [PrimeFlags](../lean/LatticeFiltration/PrimeFlags.lean) to recover the actual subgroup lists. The count uses the reduced states read directly from these lists. |

## One-sided ordering from incidence

The namespace `LatticeFiltration.FlagRepresentatives.Ordering` proves `one_sided_order` and `one_sided_chains`. Each grade may be tested on at most one side. This includes a single arbitrary cut. The hypotheses are nonzero subspaces and the triple identity

```math
(H+U)\cap(H+V)=H+(U\cap V)
```

for every partial witness sum $H$ and pair of witnesses $U,V$. The Lean input `Distributes` requires only the harder inclusion. The empty sum and the ambient space are allowed. The proof chooses a minimal strict enlargement $P$ of $H$ among partial sums. Every witness in $P$ outside $H$ now generates $P$ over $H$. The triple identity produces the shared normalized point. The proof builds the basis by filling in prime-index steps. It supplies both the ordered slices and the matrix translating the comparison to that basis.

## Mixed layers

For two-sided grades, `Ordering.Four` permits a different coordinate basis for each quadruple drawn from the primal partial sums and annihilators of dual partial sums. `Aligned.orthogonal` proves that annihilators use complementary coordinates in the dual basis. `Aligned.representative` projects off the coordinates of a subspace to give the same coset representative in every relevant summand. `Four.incidence` then derives the three distributive identities of `Ordering.Incidence` on actual subspaces. `separate` and `double_orth` derive dual separation by a coordinate functional after completing a subspace to a flag.

For a layer from $H$ to $P$, `prior_disjoint` shows that the sum $E$ of earlier dual witnesses meets the annihilator of $H$ trivially. The theorem `protected_lifts` proves that every pair of active primal witnesses still projects onto the whole layer after intersection with the annihilator of $E$. Meanwhile `reduced_sums` proves that sums of shrunk dual witnesses are intersections of original sums with the annihilator of $H$. Restriction to $P$ is injective on their sum. Then `reduced_distributes` and `reduced_order` construct a local order for these shrunk witnesses.

The global construction in `assembly` chooses the coordinates of each layer in the order required on the dual side. In `choose_vector`, a functional separating a maximal proper partial sum of the shrunk dual witnesses from their total is represented by a vector in $P$. The vector can be adjusted by $H$ to annihilate $E$. This preserves its pairings with the shrunk witnesses. `prescribe` adds this direction without changing any earlier basis vector. The recursion in `layer` processes the witnesses vanishing there and fills the remaining positions. Its first released coordinate becomes the primal pivot of `make_primal`. The proof of `glue_plan` checks both orthogonality conditions between every pair of layers, including the two sides of one layer. `two_sided_change` combines the basis change with the adaptive matrix sweeps and proves both implications at every time. `count_joint` and `incidence_comparison` transfer the result to the original probability space.

The [Euclidean comparison](../geometry/Persistence/Minimum.lean) now uses these changes to compare actual endpoint failures. The [equality proof](extremal-verification.md#necessity-and-sufficiency-at-equality) isolates a single swap at each cut. It classifies equality for the normalized endpoint law. For selected subsets this concerns the adjacent tests alone. This work proves no correctness claim about Python.

## Replay

From the repository root run

```bash
lake build LatticeFiltration.FlagRepresentatives
lake env leanchecker -v LatticeFiltration.PrimeFlags LatticeFiltration.AdaptiveFlags LatticeFiltration.FlagRepresentatives
bash ci/check_persistence.sh root
```
