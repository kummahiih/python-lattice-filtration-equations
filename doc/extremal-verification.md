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

The numbered claims retain their baseline statuses except as described here. The proofs below concern mathematical statements. No end-to-end CCXXX probability theorem has yet been obtained for Euclidean lattices.

| Claim | Current scope | Status |
| --- | --- | --- |
| A8.2 | All rational spans and their integral sections in one basis, including the stated cutoff, by `Persistence.Adaptation.nearly_minimal`. | Fully proved |
| 5.1 | `Persistence.Adaptation.four_adapted` derives integral adaptation and modular reduction from single-versus-family distribution on both sides and $6\tau\lt1$. The numerical cutoff must still imply those identities. The sharp triple and quadruple lower bounds and extremal examples remain open. | Conditional on unproved mathematical hypotheses |
| 5.2 | `Persistence.Adaptation.simultaneous` applies for $(2n+1)\tau\le1/12$. The larger constant $3c_2$ and the application to simultaneous primal and dual data remain open. | Unformalized at the stated threshold |
| 6.1 | `LatticeFiltration.FlagRepresentatives.Ordering.four_comparison` compares counts on ambient embedded chains via adaptive matrix changes. It requires nonzero witnesses and common coordinates for every four primal partial sums or annihilators of dual partial sums. The cutoff must still imply this incidence property. The interpretation as slope failure and the equality classification remain open. | Conditional on unproved mathematical hypotheses |

### Integral adaptation

The geometric declarations here lie in the namespace `Persistence.Adaptation`. They work in arbitrary finite-dimensional real inner product spaces. The ambient module $M$ is an actual discrete full integer lattice. `Normalized` means zero ambient log covolume and nonnegative log covolume on every rational span. `inside M U` is the integer submodule of $M$ in $U$. In [Geometry.lean](../geometry/Persistence/Geometry.lean), `Persistence.Full` means the span is generated over the reals by its intersection with $M$.

1. [Adaptation.lean](../geometry/Persistence/Adaptation.lean) proves `field_iff` and `lattice_iff`, the full simultaneous basis criteria. The lattice version adds `ExactSums` for the lower sums inside the intersections. A saturated submodule splits by `complement`. The summands chosen at each intersection are independent by removing a minimal index pattern. Descending induction proves spanning. For at most four spaces `distribute_pair` and `four_identities` reduce the tests to a single generator against a sum or an intersection. `reduce_surjective`, `reduce_zero_iff`, `reduce_image` and `adapted_mod` prove reduction on $M/pM$ using scalar extension. The kernel is $pM$ and each section maps onto its base change in the ambient module.
2. [Saturation.lean](../geometry/Persistence/Saturation.lean) relates the actual index to a cost difference via `cost_index`, using Mathlib's `ZLattice.covolume_div_covolume_eq_relIndex'`. Applying `Persistence.submodular` inside the generated sum gives `defect_index`, bounding the log index by the defect. Then `exact_join` proves equality of the integral sum with the full section when the defect is below one bit. This supplies every required exact sum in `four_adapted`.
3. [Angles.lean](../geometry/Persistence/Angles.lean) gives an independent proof of A8.2. For $x\in M\cap V$ outside $U$, `defect_projection` bounds the log loss from projecting away from $U$ instead of $U\cap V$ by the same defect. It uses a primitive extension of $U\cap V$ in the direction of $x$ and `Persistence.step_bound`. At defect at most $1/6$, `projection_separated` retains strictly more than three quarters of the squared norm. Applying this bound against half another projected vector gives the quadratic inequality in `pair_positive`.
4. For three sections of total cost at most $1/12$, enlarge each by the intersection of the other two. All three pairwise intersections of the enlarged spaces coincide. In the quotient by that common intersection, adding the three quadratic inequalities rules out any nontrivial relation. An integral decomposition from `exact_join` and rational spanning now give the actual distributive identity in `cheap_triple`. This proof bypasses the proposed determinant formula for the product of all principal sines. That formula itself remains unproved.
5. The bounds `trimmed_meet` and `trimmed_join` charge only strict dimension changes. Hence `distribute_exact` can apply the triple result through every partial sum while recovering the full integral section at each step. Finally `Persistence.finite_sections` in [Finiteness.lean](../geometry/Persistence/Finiteness.lean) lets `simultaneous` take the family of **all** cheap rational spans. `nearly_minimal` specializes to the exact threshold $n/(100n_0^3)$ of A8.2 with $n\le n_0$. Its existential basis precedes the universal quantifier over spans and gives both integer and real coordinate equalities.

### Probability comparison

See [matrix representatives](adaptive-flags.md) for the precise assumptions and declarations. The two-outcome diagnostic above is `LatticeFiltration.AdaptiveFlags.collapse`. The strengthened `reindexed` uses an actual inverse and an exhaustive list without repetitions. The comparison on chains uses `simultaneous`, `uniform_flags`, `chain_comparison` and the word recombination theorem in [PrimeFlags](prime-flags.md). In particular the transformed success sum is compared back to the original experiment. The hypotheses of `Ordering.Four.incidence` permit different coordinates for each quadruple. The proofs `Ordering.assembly` and `Ordering.two_sided_order` construct compatible orders across a mixed grade. Then `Ordering.two_sided_change` supplies simultaneous containment on the same history for both sides. These finite-field results still require a mathematical bridge to the Euclidean witness tests.

### Additional checked results

- **§2, primal witness criterion, fully proved.** In [Witness.lean](../geometry/Persistence/Witness.lean), `Persistence.Between.free_section` excludes a positive index below the prime. `preimageGrade`, `preimage_between` and `preimage_residual` lift an arbitrary residual subspace. For positive rank, nonnegative allowance and the strict index cutoff, `cheap_residual` proves both directions between the first-slope test and containment of the reduction of a cheap section. The duality identity and the cubic characterization remain open.
- **Lemma 8.1, fully proved.** [Counting.lean](../geometry/Persistence/Counting.lean) proves `Persistence.Counting.cheap_sections` with the stated constant and all rank quantifiers. The minimum over $j$ is expressed by the family of inequalities. `penalty` controls the loss at a fixed modulus. Within a class modulo two, `count` encodes sections by equations and generators in split coordinates. `estimate` and `cheap_sections_nonneg` supply the numerical bound. This proof does not require the manuscript's graph chart. The compactness and eventual transition in 8.2 and 9.1 do not follow from the bound alone.
- **§6, prefix version.** `LatticeFiltration.FlagRepresentatives.Ordering.prefix_comparison` instantiates the comparison at all selected adjacent prefixes. It retains the four-space and nonzero witness assumptions. The cutoff, equality and slope interpretation gaps in the table still apply.
