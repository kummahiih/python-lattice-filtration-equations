# Verification matrix for CCXXX

[Manuscript](extremal-persistence.md) · [CCXXIX matrix and status key](arithmetic-verification.md) · [Original Lean model](../lean/LatticeFiltration/ExtremalPersistence.lean) · [Python implementation](../src/lattice_filtration_equations/probability_bounds.py)

The baseline and the line numbers refer to ae829a80810824a6d02435d610b6fcc747975ad8. The [progress table](#changes-since-the-baseline) records subsequent proofs and current status changes. A status applies to the **whole** numbered mathematical claim. The targets describe the quantification and conclusion required in Lean. They are specifications, with existing formal declarations listed separately. Section numbers prefixed by A refer to CCXXIX. Paper dependencies are obligations until a declaration proves them or imports their proof. No citation alone supplies a Lean dependency.

## Conventions and essential dependencies

Each shape is a volume-one semistable Euclidean lattice with arbitrary real Gram matrix. All sections are saturated in rational spans. Cost is base-two log covolume. For a finite sequence of grades, restore the prescribed strictly increasing slopes. In probability statements use the uniform count of **embedded** complete index-$p$ chains for a prime $p$. Keep both endpoint histories of each grade on one flag. A failure at any tested cut and time prevents survival. Write $T=\log_2 p$ and $\theta_i=T-g_i$. Constants $c_j,c_*(n),t_j,h_j$ and the infimum $R_p(n)$ are those of §1, with $j,n\ge2$.

The arrows point from prerequisites to results. The geometric minimization in §8 precedes the comparison with probabilities. The argument for §9 does not require the probability conclusion of §8.

```mermaid
flowchart TD
  G["Section volume, index and duality"] --> D["§2 defect, reductions and cubic test"]
  A["A2.1, A3.1, A5.1–2 and A6.1"] --> P["§2 endpoint law"]
  G --> C["3.1 circuits and simplex"]
  C --> L["3.2 short lines"]
  D --> L
  D --> H["4.1 Gram construction and 4.2 bound"]
  P --> H
  D --> F["5.1 adaptation"]
  F --> J["5.2 full families"]
  F --> M["6.1 incidence and matrix changes"]
  L --> M
  P --> M
  M --> API["10.1 bounds and certificates"]
  A --> API
  C --> S["7.1 arbitrary primes"]
  P --> S
  D --> N["8.1 cheap section count"]
  H --> O["§8 compact minimization"]
  B["A8.3 bounded chart"] --> O
  N --> R["8.2 eventual radius"]
  L --> R
  P --> R
  O --> R
  O --> U["9.1 rigidity"]
  C --> U
  U --> E["9.2 minimizing shapes"]
  R --> E
```

The first reusable targets are determinant and index identities for sections and quotients, the distribution induced by reducing actual chains, and the criterion for simultaneous adaptation. They supply independent checks on the two comparison arguments. Neither comparison proves the other.

## Statement audit

The last column names **additional formal premises** and missing arguments. A dash in the declaration column means no Lean proof of this claim or identified partial reduction in the baseline. For such rows there are no Lean hypotheses to inspect.

| Claim and manuscript statement | Intended Lean target and mathematical assumptions | Baseline status and declarations | Required dependencies and outstanding work |
| --- | --- | --- | --- |
| [Lemma 3.1](extremal-persistence.md#3-circuits-and-the-first-line-obstruction), L182, circuit bound and equality | For every rank-$j$ circuit of $j+1$ vectors of length at most $a$, saturated volume $v\le a^j 2^{-jc_j}$. No normalization needed for this inequality. Under the shape assumptions, maximum log length equals its lower bound $c_j$ iff the span has volume one, every deletion is an integral basis and the vectors form a regular simplex after signs. | Unformalized · — | Determinant/index, Cauchy–Binet and trace equality, signed kernel minors. Construct normalized $A_j^*$, prove its dual section bounds and equality. |
| [Lemma 3.2](extremal-persistence.md#3-circuits-and-the-first-line-obstruction), L222, compatible lines | For rank $n$, $0\le\delta\lt c_*(n)$, both sets of primitive lines of log length at most $\delta$ are independent. Nonzero pairings form a matching with values $\pm1$. If $n\delta\lt T$, there is one finite-field basis with the primal lines and with the dual lines in its dual basis. | Unformalized · — | 3.1, dual semistability, integral pairing and area inequality, reduction preserving both ranks, construction of the paired basis. |
| [Theorem 4.1](extremal-persistence.md#4-a-hyperplane-before-the-simplex), L242, hyperplane obstruction | For each $j\ge2$ and $jh_j\lt T$, realize ranks $(1,j)$ at allowance $h_j$ by $G(t_j)$ with survival smaller than the cube by $p^{j-1}(p-1)/((1+\cdots+p^j)(p^j-1))$. Deduce $R_p(7)\le h_7\lt c_*(7)$ for all primes. | Computationally checked examples only · — | §2, A5.1. Construct $G(t)$ for $0\le t\le1$, prove positivity, determinant one and all section bounds. Identify the unique extra failing hyperplane and count its word and residual space. The research script checks arithmetic for a nearby rational parameter. |
| [Proposition 4.2](extremal-persistence.md#4-a-hyperplane-before-the-simplex), L318, sharp bound | For $k\ge2$ independent lattice vectors of length at most $a$ and a hyperplane of their span missing those lines of section volume at most $a^{k-1}$, prove $\log_2 a\ge h_k$. Equality forces a volume-one section basis with signed Gram matrix $G(t_k)$. | Unformalized · — | Adjoin each lift, bound the normal entry and determinant, prove the trace inequality by Schur complement and recover all equality constraints. $k\ge2$ is the domain of $h_k$. |
| [Theorem 5.1](extremal-persistence.md#5-how-much-simultaneous-adaptation-survives), L356, four subspaces | In every normalized semistable lattice, four sections of individual cost below $c_2$ admit a common integral basis and remain adapted modulo every prime. Nondistributive triples cost at least $3c_2$ in total. Rationally incompatible quadruples with adapted triples cost at least $4c_3$. Include sharp examples. | Unformalized · — | §2, 3.1 for examples. Prove the sum-intersection criterion, overlap estimates, frame determinant bound in the metric quotient, dual and two-against-two identities, saturation of integral joins and basis lifts. |
| [Corollary 5.2](extremal-persistence.md#5-how-much-simultaneous-adaptation-survives), L464, full families | In rank $n$, every family with costs at most $\tau$ and $(2n+1)\tau\lt3c_2$ has one integral adapted basis, including primal and dual-annihilator families with $\tau=(n-1)\delta$ and trivial ends omitted. | Unformalized · — | 5.1, duality. Trim sums and intersections by dimension, distribute using triples and bound indices during integral lifting. |
| [Theorem 6.1](extremal-persistence.md#6-a-uniform-comparison-by-changing-the-random-flag), L517, joint comparison and equality | For every selected set of vulnerable cuts with $0\le\theta_i\lt6c_2/(5m-4)$ when larger incident rank $m\ge2$, and no extra condition between lines, couple uniform histories at fixed word. Every selected failure must imply cubic failure at the same cut and time. Deduce minimality and characterize equality by full incident short lists and affordable largest pairs. | Abstract logical reduction only · `longest`, `rectangle`, `comparison` | A5.1–2, §2, 3.2, 5.1. Baseline assumes compatible targets, a maximal prescription, supplied covers and pointwise weight and event hypotheses. Still need geometric incidence at the cutoff, ordered layers, simultaneous changes on invertible matrices, induced flag law and the equality argument by single swaps. |
| [Theorem 7.1](extremal-persistence.md#7-competing-cubic-failures-at-small-primes), L708, simplex obstruction | For every $j\ge2$ and prime $p$, at gap $T-c_j$ on $(1,j)$, prove conditional simplex survival at most cubic for each word, strictly less after exactly $j-1$ initial right drops. Deduce strict total loss. | Computationally checked examples only · — | §2, 3.1, A5.1. Derive conditional counting with nonzero columns and full rank. Cover witnesses paying index, Gaussian and binomial bounds, all prime ranges and positive word masses. `tails()` checks selected inequalities only. |
| [Lemma 8.1](extremal-persistence.md#8-exact-reduction-for-large-primes), L880, section count | For $2\le n$, $m\le n$, $\delta\le c_*(n)$ and rank $r$, bound the number of cheap sections by $B_n^r$ with $K=1+\lfloor\log_2 n\rfloor$, $B_n=2^{n+2K\log_2 n}$. | Unformalized · — | §2 integral defect. Prove injectivity modulo $2^K$, then bound low-rank graph lifts of a class modulo two. |
| [Theorem 8.2](extremal-persistence.md#8-exact-reduction-for-large-primes), L904, fixed-rank transition | For $n\ge2$, attain $\rho(n)$ on a shape of rank $2\le m\le n$, $m$ independent primitive vectors and a nonzero section avoiding their lines. Show $R_p(n)\le\rho(n)$ if $T\gt n\rho(n)$, with equality and endpoint failure for $p\gt32nB_n^2$. | Unformalized · — | A8.3 compact chart, §2, 3.1–2, 4.1 construction, 8.1, A5.1–2. Prove compact attainment, residual witness and conditional comparison of one grade on the same flag, including the missing-line savings and higher-rank errors. |
| [Theorem 9.1](extremal-persistence.md#9-solving-the-large-prime-optimization), L979, rigidity | Prove $\exists N\ge2,\ \forall n\ge N$, $\rho(n)=h_n$ and every minimizer has rank $n$, Gram matrix $G(t_n)$ and sum-zero hyperplane up to signs and isometry. | Unformalized · — | §8 minimization, 3.1, 4.1–2. Control projections and their integral section volumes under repeated contraction. Prove uniform asymptotics along arbitrary sequences, including the rank-one steps and eventual strict decrease. |
| [Corollary 9.2](extremal-persistence.md#9-solving-the-large-prime-optimization), L1130, first minimizing shapes | For all sufficiently large $n$ and $p\gt32nB_n^2$, at allowances at most $h_n$ a minimum occurs among cubes and, in rank $n$, $G(t_n)$ and its dual. For $(1,n)$ the deformation is unique at $h_n$ and stays minimizing on $[h_n,h_n+\eta_n)$ for some $\eta_n\gt0$ uniform in those primes, with the 4.1 probability difference. | Unformalized · — | 8.2 replacement argument, 9.1, 4.1. Exclude second extra sections and extra ranks by compactness with fixed integer data. Show the hyperplane gain persists. |
| [Theorem 10.1](extremal-persistence.md#10-exact-probability-certificates), L1194, certificate semantics | For each prime and valid canonical quotient profile, prove the rational algorithm encloses every realization's survival probability. A true cubic flag certifies attainment by the cube. Equality of endpoints forces the exact probability. Check stored and input-bound replay separately. | Computationally checked examples only · — | A3.1, A5.1–3, A6.1, §2 and 6.1. Need the nested-pair count for both orders, finite differences, prefix recurrence, factorization, exact strict cutoff and early exit. A profile supplied without proof of canonicality cannot certify its source metric. |

## Baseline declarations and review checks

The namespace is `LatticeFiltration.ExtremalPersistence`. The module imports `Std` and has three separate proofs. `longest` compares functions via `Agrees` and assumes its best witness. `rectangle` assumes two `Covers` statements and works on two supplied counts at each common time. `comparison` inducts on a list using `mass`. Its left side sums over `ws.map change`. These lemmas do not compose into a probability proof without additional mathematics.

For two equally weighted outcomes, a constant map sending both to the failing outcome preserves each weight and makes the transformed success sum zero. The original success sum can still be one. This is a counterexample to **dropping the mapped list** in the conclusion of `comparison`, even with the actual success set empty. It does not refute that Lean declaration or the manuscript's proposed bijection.

The conditional comparison of §8 must distinguish a one-dimensional test space from one with dimension at least two. The latter condition makes the primal quotient by a hit line nonzero in the conditional avoidance estimate. For §9, the circuit bound gives zero saving at rank one. The orthogonality of successive projection directions and the use of distinct diagonal entries of the frame operator are essential to the proposed substitute estimate.

The research checks in [extremal_persistence.py](../research/extremal_persistence.py) use exact rational inequalities. The [independent flag tests](../tests/test_probability_bounds.py) check finite cases. No proof about Python follows from the integer threshold arithmetic in `LatticeFiltration.ArithmeticPersistence.verify_cutoff`, which assumes an exact ratio and addresses the modulus test rather than the comparison cutoff in §10. In particular certificate replay using the same counting code can reproduce a systematic error.

## Changes since the baseline

The table below supersedes the corresponding baseline rows. The comparison uses the original embedded-chain count and the actual modified endpoints of a sequence of normalized grades. The general transfer from an arbitrary filtered ambient Euclidean lattice to this sequence and the classification of every minimizing shape are separate obligations.

| Claim | Current scope | Status |
| --- | --- | --- |
| A8.2 | All rational spans and their integral sections in one basis, including the stated cutoff, by `Persistence.Adaptation.nearly_minimal`. | Fully proved |
| 3.1 | `Circuit.volume_bound` for the saturated span, `Circuit.exists_long` and the two directions of `Circuit.max_log_eq` in [Circuit.lean](../geometry/Persistence/Circuit.lean). | Fully proved |
| 5.1 | `four_subspaces`, `incompatible_three`, `incompatible_four`, `Simplex.sharp_three` and `Simplex.sharp_four`. No distributivity or saturation assumption on the four cheap sections. | Fully proved |
| 5.2 | `full_family`, `full_family_dual` and `cheap_families` at the strict $3c_2$ threshold. | Fully proved |
| 6.1, incidence | `FiniteIncidence.geometric_four` and `geometric_change` derive the required finite-field hypothesis and change from the numerical cutoff and normalized geometry. | Fully proved |
| 6.1, coupling and minimum for normalized grades | `FiniteIncidence.coupling` and `cubic_minimum` compare the actual modified endpoints for selected cuts at every prefix. The cubic grades are constructed in the same Euclidean spaces. | Fully proved |
| 6.1, complete statement | The equality characterization and the general identification of all projected histories with the original canonical survival experiment still need proofs. | Unformalized in full |

### Circuits and sharp examples

In the namespace `Persistence.Adaptation`, `Circuit` takes $d+1$ lattice vectors spanning dimension $d$ with independent deletions. The bound uses the integral indices of those deletions, Cauchy–Binet and the spectrum of the frame operator. At equality `OptimalCircuit` specifies volume one, an integral basis for each deletion and the signed regular simplex Gram matrix. [Sharpness.lean](../geometry/Persistence/Sharpness.lean) constructs the normalized projection of the integer coordinate vectors onto the sum-zero hyperplane in every rank at least two. The proof of semistability uses invariance of the maximal minimum-cost section under transpositions. The simplex gives the two sharp thresholds in §5.1. The separate extremal section bounds on its dual in §3 require further work.

### Integral adaptation

The geometric declarations here lie in the namespace `Persistence.Adaptation`. They work in arbitrary finite-dimensional real inner product spaces. The ambient module $M$ is an actual discrete full integer lattice. `Normalized` means zero ambient log covolume and nonnegative log covolume on every rational span. `inside M U` is the integer submodule of $M$ in $U$. In [Geometry.lean](../geometry/Persistence/Geometry.lean), `Persistence.Full` means the span is generated over the reals by its intersection with $M$.

1. [Adaptation.lean](../geometry/Persistence/Adaptation.lean) proves `field_iff` and `lattice_iff`, the full simultaneous basis criteria. The lattice version adds `ExactSums` for the lower sums inside the intersections. A saturated submodule splits by `complement`. The summands chosen at each intersection are independent by removing a minimal index pattern. Descending induction proves spanning. For at most four spaces `distribute_pair` and `four_identities` reduce the tests to a single generator against a sum or an intersection. `reduce_surjective`, `reduce_zero_iff`, `reduce_image` and `adapted_mod` prove reduction on $M/pM$ using scalar extension. The kernel is $pM$ and each section maps onto its base change in the ambient module.
2. [Saturation.lean](../geometry/Persistence/Saturation.lean) relates the actual index to a cost difference via `cost_index`, using Mathlib's `ZLattice.covolume_div_covolume_eq_relIndex'`. Applying `Persistence.submodular` inside the generated sum gives `defect_index`, bounding the log index by the defect. Then `exact_join` proves equality of the integral sum with the full section when the defect is below one bit. This supplies every required exact sum in `four_adapted`.
3. [Angles.lean](../geometry/Persistence/Angles.lean) gives an independent proof of A8.2. For $x\in M\cap V$ outside $U$, `defect_projection` bounds the log loss from projecting away from $U$ instead of $U\cap V$ by the same defect. It uses a primitive extension of $U\cap V$ in the direction of $x$ and `Persistence.step_bound`. At defect at most $1/6$, `projection_separated` retains strictly more than three quarters of the squared norm. Applying this bound against half another projected vector gives the quadratic inequality in `pair_positive`.
4. For three sections of total cost at most $1/12$, enlarge each by the intersection of the other two. All three pairwise intersections of the enlarged spaces coincide. In the quotient by that common intersection, adding the three quadratic inequalities rules out any nontrivial relation. An integral decomposition from `exact_join` and rational spanning now give the actual distributive identity in `cheap_triple`. This proof bypasses the proposed determinant formula for the product of all principal sines. That formula itself remains unproved.
5. The bounds `trimmed_meet` and `trimmed_join` charge only strict dimension changes. Hence `distribute_exact` can apply the triple result through every partial sum while recovering the full integral section at each step. Finally `Persistence.finite_sections` in [Finiteness.lean](../geometry/Persistence/Finiteness.lean) lets `simultaneous` take the family of **all** cheap rational spans. `nearly_minimal` specializes to the exact threshold $n/(100n_0^3)$ of A8.2 with $n\le n_0$. Its existential basis precedes the universal quantifier over spans and gives both integer and real coordinate equalities.

### Sharp four-space proof

The following proof of 5.1 uses a single relation in place of the manuscript's determinant estimate for arbitrary blocks of frames.

1. In [SharpTriple.lean](../geometry/Persistence/SharpTriple.lean), `relation3` lifts a failed distribution to an integral relation modulo the sum of pair intersections. [Triangle.lean](../geometry/Persistence/Triangle.lean) estimates the three normalized squared areas. The sum is at most $9/4$. The projection defect inequality and a supporting line for the logarithm give `triple_penalty`, including half the cost of **any** pair intersection.
2. In [Four.lean](../geometry/Persistence/Four.lean), `meet4` uses each proper triple to control a deletion after adjoining the common sum of pair intersections. `four_cost` charges the common sum twice by submodularity. A failed test under the putative cost bound yields four integral relation vectors, all nonzero in the quotient. [GramLoss.lean](../geometry/Persistence/GramLoss.lean) bounds the loss in each projected triple by successive orthogonal projections. [Frame.lean](../geometry/Persistence/Frame.lean) bounds the sum of the four normalized Gram determinants by $64/27$. [Tetrahedron.lean](../geometry/Persistence/Tetrahedron.lean) turns these inequalities into the log cost bound. This suffices even if there are additional independent relations.
3. [FourSpace.lean](../geometry/Persistence/FourSpace.lean) applies `sharp_four` on both the lattice and its Euclidean dual. The earlier criterion now supplies the simultaneous basis. [Rational.lean](../geometry/Persistence/Rational.lean) proves equivalence of real and rational adaptation for full sections by transporting finite sums and intersections to scalar extension over the rationals. [Obstruction.lean](../geometry/Persistence/Obstruction.lean) states both total lower bounds directly over that rational module.
4. [FullFamily.lean](../geometry/Persistence/FullFamily.lean) instantiates the dimension trimming and lifting argument with the sharp triple bound. The simultaneous assertion concerns all qualifying sections, with one basis chosen before the sections.

### Probability comparison

See [matrix representatives](adaptive-flags.md) for the precise assumptions and declarations. The two-outcome diagnostic above is `LatticeFiltration.AdaptiveFlags.collapse`. The strengthened `reindexed` uses an actual inverse and an exhaustive list without repetitions. The comparison on chains uses `simultaneous`, `uniform_flags`, `chain_comparison` and the word recombination theorem in [PrimeFlags](prime-flags.md). In particular the transformed success sum is compared back to the original experiment. The hypotheses of `Ordering.Four.incidence` permit different coordinates for each quadruple. The proofs `Ordering.assembly` and `Ordering.two_sided_order` construct compatible orders across a mixed grade. Then `Ordering.two_sided_change` supplies simultaneous containment on the same history for both sides.

The bridge uses the namespace `Persistence.FiniteIncidence`.

1. [Duality.lean](../geometry/Persistence/Duality.lean) and [Pairing.lean](../geometry/Persistence/Pairing.lean) construct the metric dual and the perfect pairing after reduction. `Persistence.dual_endpoint` converts the left last slope into a first slope on the annihilator. `Persistence.reduction_orthogonal` identifies that pairing's coannihilator with reduction of the complementary rational section.
2. [Failure.lean](../geometry/Persistence/Failure.lean) proves `Persistence.paired_failure` with witnesses whose **combined** thresholds fit the allowance. Charging the full allowance twice gives only the necessary condition `failure_hits`. [PartialSums.lean](../geometry/Persistence/PartialSums.lean) proves the stronger relative cost bound above any included section and the exact reduction of partial sums. [Mixed.lean](../geometry/Persistence/Mixed.lean) uses the overlap penalty on the majority side to exclude a bad triple even when its individual costs exceed $c_2$.
3. [GeometricIncidence.lean](../geometry/Persistence/GeometricIncidence.lean) lifts every mixed member to a rational span. `four_of_triples` applies since every lifted cost is strictly below $c_3$. Rank one uses only the full nonzero section of cost zero. [FiniteIncidence.lean](../geometry/Persistence/FiniteIncidence.lean) transports each resulting basis to the finite matrix coordinates. `observed_preimage` identifies the lifted residual with the actual subgroup state in integral coordinates.
4. [Comparison.lean](../geometry/Persistence/Comparison.lean) takes the maximum incident allowance in `Qualifies.budgets`, with zero for unused grades. `simultaneous_failures` uses one product of bijections for all words, cuts and prefix counts. [Cubic.lean](../geometry/Persistence/Cubic.lean), [CubicModel.lean](../geometry/Persistence/CubicModel.lean) and [CubicEndpoint.lean](../geometry/Persistence/CubicEndpoint.lean) prove the geometry of the cube. `cubic_failure` in [Minimum.lean](../geometry/Persistence/Minimum.lean) gives both directions for cubic endpoints. Then `coupling` transfers simultaneous failures and `compare_history` cancels the common positive fiber multiplicity and sums counts over words. `cubic_minimum` has no incidence, comparison map, probability law or supplied extremizer premise.

The event `survives` tests the incoming and outgoing slopes of modified normalized grades with the original slope gap restored. The count `PrimeFlags.NoMore` compares subsets of the same ambient experiment and hence has a common denominator. At a single split, `Split.surviving_fiber` separately treats actual Euclidean vertices. Extending that identification to every projected block at once remains open.

The equality condition uses the maximum on the left dual side plus the maximum on the right primal side. Pooling the two lists would give an incorrect statement. The [21-flag regression](../tests/test_probability_bounds.py) checks this distinction on an oblique plane and a line. It proves no general equality claim.

### Additional checked results

- **§2, primal witness criterion, fully proved.** In [Witness.lean](../geometry/Persistence/Witness.lean), `Persistence.Between.free_section` excludes a positive index below the prime. `preimageGrade`, `preimage_between` and `preimage_residual` lift an arbitrary residual subspace. For positive rank, nonnegative allowance and the strict index cutoff, `cheap_residual` proves both directions between the first-slope test and containment of the reduction of a cheap section. See the dual and cubic endpoint results above.
- **Lemma 8.1, fully proved.** [Counting.lean](../geometry/Persistence/Counting.lean) proves `Persistence.Counting.cheap_sections` with the stated constant and all rank quantifiers. The minimum over $j$ is expressed by the family of inequalities. `penalty` controls the loss at a fixed modulus. Within a class modulo two, `count` encodes sections by equations and generators in split coordinates. `estimate` and `cheap_sections_nonneg` supply the numerical bound. This proof does not require the manuscript's graph chart. The compactness and eventual transition in 8.2 and 9.1 do not follow from the bound alone.
