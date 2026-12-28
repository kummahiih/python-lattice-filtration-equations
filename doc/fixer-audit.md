# What does fixing a second vector cost?

[Shared obstructions](shared-obstructions.md) ·
[Earlier overlap audit](overlap-audit.md) ·
[Rubinstein §13](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=46)

[The common-vector test](frame-separation.md#the-first-line-forces-the-whole-flag)
forces the first line in both actions. It uses a stronger premise
than the nonzero matrix coefficient studied here.

For the second moment in the shortened Alpöge–Claude argument,
fixing the first frame vector constrains the image of **every**
later one. At a residue field of size $q$, the share of the remaining
mass that fixes the second vector is exactly $1/q$. This rules out
a proposed second factor $b^{-6K}$ at the same place. It also gives
a family of exactly orthogonal translates.

These are written deductions from the readable development at
[`72fead1`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
The last section revisits the conditional bounds of the earlier audit.
It does not enter the proof about the second vector.

## 1. The weight and its support

Take `D : New.Data P`, its [admissible filling](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L496-L538)
`S = D.filling` and the associated Weil data. Use $K$ for `𝔰.k`,
$h=\varrho+1$ and $s=K+2h-1$. There are $f$ chosen places above
each of the two level primes, as many as there are infinite places.
The group $G$ is the product of general linear groups of size $s$
over the residue fields at the chosen places.

Use the weight `secondMoment (S.amplitudeSum .full Set.univ) {g}`
with **all** rational terms and the uncut Bessel function. For
$B$ the [scaled Poincaré map](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L120-L178)
on the full source and the action `D.levelRepresentation`,
the [amplitude blocks](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L90-L150) give

```math
\Theta(g)=\|B^\ast g B\|_{\mathrm{HS}}^2.
```

Write $\Theta(A)$ for a sum over a subset.

Fix a chosen place over either prime. Choose one of the two actions
[defined in `Climbing`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L129-L182),
the ordinary action at the chosen place or the inverse adjoint at
its conjugate. Write $g$ also for the resulting local matrix. The
latter convention identifies the frame vectors with the corresponding
covectors under the Gram matrix. First use one action at a time. Write the ordered frame as $e_1,\ldots,e_h$ with
$e_h=z$, and $F_i=\mathrm{span}(e_1,\ldots,e_i)$, $F_0=0$.

Two upstream facts matter.

1. For integral Bessel unipotents $u,u'$, multiplying by their
   reductions on the left and right changes each amplitude block
   by a scalar of absolute value one. A nonzero block forces
   `Agrees`, meaning that the characters of $u,u'$ agree whenever
   $\bar u g=g\bar u'$. See
   [`amplitudeSum_besselU_mul` and `amplitudeSum_eq_zero_of_not_agrees`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/AmplitudeSums.lean#L841-L876)
   with the stable set of all terms. Thus $\Theta$ is invariant under
   both multiplications and is supported on agreeing elements.
2. In the chosen action we can realize every upper unitriangular
   transformation of the frame, supported at this one component,
   by such reductions. Indeed, extend by the identity off the frame.
   The first $h-1$ vectors are singleton blocks, and $z$ is in the
   middle block, so every changed entry is strictly above the block
   diagonal. Use [`mem_reducedImage_besselU`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean#L291-L317).
   The [inverse adjoint](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean#L181-L216)
   preserves this block group and is bijective on it.

**Support lemma.** If $g$ agrees and $g e_1=e_1$, then
$g e_i-e_i\in F_{i-1}$ for every $i$. In particular this holds on
the support of $\Theta$ inside the fixer of $e_1$.

**Proof.** Lift $g$ by `IsAdmissible.reduction_surjective`.
The pair $(1,1)$ occurs in the first columns of the frame and its
image. Agreement propagates this pair to each subsequent index by
[`pairOccursInColumnsAt_succ_of_agree`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L1018-L1037).
In other words, at index $i$ there exist $v,v'\in F_{i-1}$ with
$e_i+v=g(e_i+v')$. By induction $gF_{i-1}=F_{i-1}$, proving the claim.
The arithmetic input is the [identity on all annihilating forms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L945-L960)
proved there with Eichler maps. The compact edition uses the same
mechanism inside [`BoxPartition`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/BoxPartition.lean#L151-L212)
and also has [block covariance and vanishing](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/AmplitudeSums.lean#L181-L194).
Its [corresponding weight](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L301-L337)
is `energy (S.amplitudeSum .univ) {g}` with
[default `Side.full`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/BesselSystem.lean#L111).
For the elementary changes $e_j\mapsto e_j+t e_i$ with $i\lt j$,
specialize the [Eichler construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/BoxPartition.lean#L184-L206)
to $x=e_i$, the coordinate form at $e_j$, the cut just after $i$
and a lift of $t$ at this place. Products give all the required
upper unitriangular changes.

## 2. A sharp bound on one side at one place

Let $H_j$ fix $e_1,\ldots,e_j$ pointwise. More generally, let
$H(L)$ fix a $j$-dimensional subspace $L$ of the frame pointwise,
where $1\le j\le h$. Let $a_1\lt\cdots\lt a_j$ be the indices at
which $\dim(L\cap F_i)$ increases.

**Proposition.** With the above hypotheses,

```math
\Theta(H(L))\le
q^{-\sum_{i=2}^{j}(a_i-1)}\Theta(\mathrm{Fix}(e_{a_1})).
```

Equality holds whenever $a_1=1$. In particular,

```math
\Theta(H_j)=q^{-\binom{j}{2}}\Theta(H_1).
```

**Proof.** Choose a basis of $L$ of the form
$e_{a_i}+v_i$ with $v_i\in F_{a_i-1}$. These can be specified
as the corresponding columns of a single upper unitriangular matrix.
Conjugation invariance under this matrix reduces to the coordinate
subspace with indices $a_i$. Inside $\mathrm{Fix}(e_{a_1})$ prescribe

```math
g e_{a_i}=e_{a_i}+w_i,\qquad w_i\in F_{a_i-1},\qquad i=2,\ldots,j.
```

Each tuple of prescriptions gives a left coset of the pointwise
fixer of the coordinate subspace. Its representative can again
be taken upper unitriangular, with the column at $a_1$ unchanged.
All cosets therefore have the same weight. They are disjoint and
there are $q^{\sum_{i=2}^j(a_i-1)}$ of them. If $a_1=1$, the support
lemma shows that these cosets take all the weight in $H_1$.

The proof also works inside any prescribed event on the other
components. For example, each additional **prefix** column $j$ at
this place then costs exactly $(j-1)\log q$ in negative log share,
when the conditioning mass is positive. No independence of places
is required.

**Both actions at the same place.** Let $H_{j,k}$ fix the first $j$
ordinary columns and the first $k$ inverse-adjoint columns, with
$1\le j,k\le h$. Then

```math
\Theta(H_{j,k})=q^{-\binom{j}{2}-\binom{k}{2}}\Theta(H_{1,1}).
```

Apply the support lemma twice. To count the cosets we can prescribe
the two upper unitriangular actions independently. Indeed, order the
last block by the paired indices in the
[hyperbolic Gram matrix](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Groups/BesselGroups.lean#L119-L147)
with [middle block](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean#L596-L602) $J_0$.
For a reduced unipotent

```math
u=\begin{pmatrix}A&D&F\cr 0&I&E\cr 0&0&C\end{pmatrix}
```

the matrices on the two frames have first blocks $A$ and $C^{-T}$
and additions to the last column $Dz$ and $-C^{-T}E^T J_0 z$.
These blocks can be arbitrary upper unitriangular matrices since
the last block has reversed levels. The additions are arbitrary
since $D,E$ are unrestricted and $J_0 z\ne0$. All prescriptions
are realized by §1. This gives no independence assertion about
the two **first** fixers.

**Why a second large saving is impossible.** The weight is of
[positive type](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L567-L580).
For any subgroup $H$, write $\Theta(a^{-1}b)=\langle u_a,u_b\rangle$.
Group $\sum_a u_a$ into the $[G:H]$ left cosets. Its squared norm
is $|G|\Theta(G)$ and the sum of the squared coset norms is
$|G|\Theta(H)$. Cauchy–Schwarz gives
$\Theta(H)\ge\Theta(G)/[G:H]$. Hence

```math
\Theta(H_2)\ge\frac{\Theta(G)}{q(q^s-1)}.
```

This also contradicts a bound expressed in the usual main term.
Write $n$ for the full source dimension, $P$ for good projection,
$D$ for its rank and $`M_0=n^2/(\mathrm{deg}\cdot\mathrm{mass}_s)`$.
The original [near-isometry and dimension comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L251-L303)
give $`\|PB\|_{\mathrm{HS}}^2\ge(1-5b^{-4})n`$ and
$D\le |G|\mathrm{deg}\cdot\mathrm{mass}_s$. With
$A=\mathbb E_g[gBB^\ast g^\ast]$, we have

```math
D \Theta(G)/|G|=D \mathrm{tr}(A^2)
\ge \mathrm{tr}(PA)^2=\|PB\|_{\mathrm{HS}}^4.
```

Thus $\Theta(G)\ge(1-5b^{-4})^2 M_0$. Since
$q\le b^{11}$, $2000h\le K$ and $b\ge1000$ by the [parameter bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L88-L145),
$q^{s+1}\le b^{11.011K}$. In particular

```math
\Theta(H_2)\gt (1+9b^{-4})M_0 b^{-12K}.
```

This refutes the proposed uniform two-column estimate for the actual
weight under these inputs. Even after fixing the first column, an
estimate of the requested size would need the conditional image of
the second to spread over far more than $q$ possibilities.
Agreement confines it to $e_2+F_1$ and unipotent symmetry makes it
uniform there. A possible remaining question is whether one can
exploit cancellation in the **signed** incidence sum for higher
nullities [in §5](overlap-audit.md#5-removing-the-constant-part-of-incidence)
before taking absolute values.

### A finite check

Act on ordered pairs of independent binary vectors in dimension three.
Represent a vector by its bit mask. The vector `v` below is supported on
the upper unitriangular orbit of $(e_2,e_3)$, with the sign given by
the sum of the simple-root entries. The squared matrix coefficient
is a positive-type weight. This tests the counting mechanism, independently
of the arithmetic inputs. The last check uses the first two vectors
and the inverse adjoint for the anti-diagonal Gram matrix. A fixed
dual prefix then means the last rows agree with the identity.

```pycon
>>> from itertools import permutations, product
>>> G = [g for g in permutations(range(1, 8), 3) if g[0] ^ g[1] != g[2]]
>>> def act(g, x):
...     return (g[0] if x & 1 else 0) ^ (g[1] if x & 2 else 0) ^ (g[2] if x & 4 else 0)
>>> v = {(2+a, 4+b+2*c): (-1)**(a+c) for a,b,c in product(range(2), repeat=3)}
>>> def weight(g):
...     return sum(sign*v.get((act(g, x), act(g, y)), 0)
...                for (x,y), sign in v.items())**2
>>> def mass(*labels):
...     return sum(weight(g) for g in G if all(act(g, x) == x for x in labels))
>>> len(G), mass(), mass(1), mass(1,2), mass(1,2,4)
(168, 768, 512, 256, 64)
>>> mass(1,4), mass(1,6), mass(2,4), mass(2) // 4
(128, 128, 72, 80)
>>> def mixed(j, k):
...     return sum(weight(g) for g in G if g[:j] == (1, 2)[:j] and
...                all(((x >> i) & 1) == (i == a)
...                    for i in range(3-k, 3) for a, x in enumerate(g)))
>>> [mixed(j, k) for j, k in product((1, 2), repeat=2)]
[512, 256, 256, 128]

```

### A consequence for rank

Let $T\le H_1$ act upper unitriangularly on the frame, meaning
$g e_i\in e_i+F_{i-1}$ for all $i$, with no further constraints on the
other columns. Distinct left cosets of $T$ in $H_1$ give orthogonal
translates of $B$ by the support lemma. This survives good projection
and restriction to any source subspace $R$.

Indeed block covariance at the identity gives
$B^\ast\bar u B=\chi(u) B^\ast B$ with $\chi$ the unitary character
in the agreement condition, using the conjugate of the amplitude
matrix. Expanding $`\|\bar u Bx-\chi(u)Bx\|^2`$ gives zero.
Since $P$ commutes with the action, $L=PB|_R$ obeys the same
eigenrelation. If $\bar u g=g\bar u'$ and the two character values
differ, computing $L^\ast\bar u g L$ in two ways gives
$L^\ast gL=0$. Thus nonagreement still forces orthogonality.
For distinct coset representatives $g_i,g_j$, the element
$g_i^{-1}g_j$ fixes $e_1$ and lies outside $T$, so cannot agree.

One can therefore take

```math
[H_1:T]=\prod_{i=1}^{h-1}\frac{q^s-q^i}{q^i}
```

mutually orthogonal translates. Count independent extensions of
$e_1$ and divide by the number of upper unitriangular choices.
One can also take products of these choices over distinct components.
Right multiplication of a translate index by $\bar u$ always leaves
its image unchanged.

**How far does this get?** Fix $e_1$ in both actions at every
component, forming $\Gamma$. Let $T_{\mathrm{all}}\le\Gamma$ impose
the upper unitriangular conditions in both actions everywhere.
As above, coset representatives in $\Gamma$ give orthogonal
translates. Yet, even taking one per coset, the fraction of target
dimension covered is at most $2b^{-24Kf}$.

Indeed, the local orbit of the first vector and corresponding
covector consists of nonzero vectors paired with nonzero forms
annihilating them, by extension of adapted bases. Hence

```math
[G:\Gamma]=\prod_{i=0}^1\big((p_i^s-1)(p_i^{s-1}-1)\big)^f
\ge b^{40Kf},
```

using $p_i\ge b^{10}$ and $2s-3\ge 2K$. The reduced Bessel
subgroup $\bar S$ lies in $T_{\mathrm{all}}$ by its
[product decomposition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean#L584-L603)
and the [fixing property](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L189-L205)
of its second factor. The trace inequality above and the
[upper bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L266-L280)
on $\Theta(G)$ give $D\ge |G|n^2/(2M_0)$. Thus the fraction is at most

```math
\frac{n[\Gamma:T_{\mathrm{all}}]}{D}
\le\frac{2M_0}{b^{40Kf} n|\bar S|}\le 2 b^{-24Kf}.
```

The [admissibility bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L489-L519)
gives $M_0/(n|\bar S|)\le(p_0p_1/b^6)^{Kf}\le b^{16Kf}$.
This limits only the specified construction. It does not bound
arbitrary orthogonal collections or improve the index estimate.

## 3. What the two proofs give at distinct places

Now use only the $f$ chosen places over the **first** prime,
with $q=p_0$. Write $R_0=b^{6K}$ and $M_\star=(1+9b^{-4})M_0$.
For any subset $J$ of these places, specify one nonzero frame
combination on either side at each place. The common pointwise
fixer $\Gamma_J$ satisfies

```math
R_0^{|J|}\Theta(\Gamma_J)\le M_\star.
```

In the [readable proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L437-L513)
the hypotheses include positive type and $\Theta(1)\le 2n$.
The maximizing pair bounds every normalized mass on the left.
Apply `h_max` to the specified $J$ and vectors, completed by arbitrary
nonzero choices elsewhere. This replaces just the comparison with the
empty set. The argument establishing the maximum, including its
singular-minor lemma, stays intact.

The [compact proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L220-L257)
already exposes this result in `sum_le_of_positive_type`. Its
nonnegative positive-type weight can be any such weight supported
on the fixer and dominated on all subsets by the full energy.
Restriction of a positive-type weight to a subgroup, extended by
zero, qualifies when the original weight is so dominated. Tensor
the Gram vectors with coordinate vectors of their left cosets.
Compact uses reverse induction, adjoining a fixed vector by the same
construction with orbit labels. Support alone does not give the
two-sided invariance used in §2 for a dominated weight.

**Status of the extraction.** The optional
[patch](../research/upstream/fixer/fixer-extraction.patch) exposes `secondMoment_fixer_le` in
the readable proof and recovers `sum_secondMoment_le` at the empty
set. It applies cleanly with `git apply --check` from the root of the
pinned upstream checkout. It is an uncompiled proposal in the upstream
types, outside the local Lean build. The affected source retains its
[notice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE)
and [Apache license](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/LICENSE).
The patch does not change arithmetic constants.

**One place suffices for the error in §4 below.** At any single
chosen place, for a leading minor of size $m\lt h$, the vector
and dual stabilizer masses are at most $Y=M_\star/R_0$.
Use the [original singular-minor theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/PositiveType.lean#L148-L211)
directly on $G$, with this **absolute** $Y$. By the
[frame identifications and prime bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L305-L390),

```math
q\Theta(\text{minor singular})
\le 2\Theta(G)+q^{m+s/2}Y\le3M_\star.
```

The relative hypothesis of `sum_leadingMinor_eq_zero_le` need
not hold on $G$. The absolute version above avoids that substitution.
Every [non-open element](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L268-L276)
has a singular minor at the chosen place, so

```math
\Theta(\mathrm{nonopen})\le3h M_\star/q\le4h b^{-10}M_0.
```

This removes the tensor estimate of [audit §7](overlap-audit.md#7-simultaneous-stabilizers-at-different-places)
from the refinement of the total mass. That estimate remains useful
for joint nullities. Using the fixer result **to prove itself** by
this shortcut would be circular.

## 4. Checking the factors before rounding

This is a written implication for the data and intermediate estimates
of [audit §§4 and 8](overlap-audit.md#8-keeping-the-dependence-on-the-field-and-the-rank).
The rounded `IsAdmissible` fields alone do not suffice. The following
checks trace the factors through the readable files. They have not
been replayed through the modified analytic declarations in Lean.

Write $x=b^{-10}$, $z=2^{-\varrho}$ and
$t=Cx$ with $C=1+f(1+q_2+2s)$, where $q_2$ is the auxiliary
modulus. We use $z\le x$ from the
[actual data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/FillingData.lean#L448-L455),
$C\le b$ as in §8, and $N\gt p_i\ge b^{10}$.
Only the open mass with **zero** places fixed needs improvement.

**Siegel and the finite sieve.** In
[`SiegelTopBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/SiegelTopBound.lean#L423-L448),
the ideal zeta estimate at power one supplies $1+z$ before the
comparison at line 437. In [`siegel_constant_eq`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/SiegelTopBound.lean#L318-L346)
this is the same nonnegative scalar on both sides, including the
finiteness check. The [sphere bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/SiegelTopBound.lean#L792-L812)
multiplies by it. The [real comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/SiegelTopBound.lean#L935-L966)
uses nonnegative real part, positive mass ratio and finite factors,
so it passes through unchanged. In
[`FiniteSieveSystem`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/FiniteSieveSystem.lean#L64-L85)
the volume bound and the shell error sum to $1+2\cdot2^{-h}=1+z$.
Retain `h_main_term` at line 80, omit the rounding there, and carry
$1+z$ through the [cleared floor bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/FiniteSieveSystem.lean#L172-L231)
and [`exists_intermediateGroup_sieveSystem`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/FiniteSieveSystem.lean#L280-L299).
With $J$ empty the denominator is one. The
[`sieve` theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/GlobalSieve.lean#L1145-L1165)
multiplies only its main term by this mass parameter.

**Frame mass.** The sharper comparison of the earlier audit follows
by summing [the individual logarithmic errors](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FrameMass.lean#L217-L278)
and adding twice $f$ times the [level error](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FrameMass.lean#L40-L49).
There is a shorter route for this particular constant. Write $H$
for the order of the reduced Bessel subgroup `besselH`, $n_X$ for
the class count, $d$ for the number of Bessel coordinates,
$\mu_i$ for the mass in rank $i$, and $S_\infty$ for the product of sphere
masses in ranks $K+1,\ldots,s$ over all infinite places.
The [frame product](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FrameMass.lean#L236-L248)
is $(N^K)^f S_\infty$. Divide the
[exact expression before the final comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FillingAdmissible.lean#L571-L587)
by its positive scale and $M_0$. Substitute
$n_X=H(N^K-1)^f\mu_K$ from the [class count](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FillingAdmissible.lean#L431-L441).

```math
\frac{H n_X (N^K)^f S_\infty d^2/\mathrm{deg}}
     {n_X^2 d^2/(\mathrm{deg}\cdot\mu_s)}
=\left(\frac{N^K}{N^K-1}\right)^f\frac{S_\infty\mu_s}{\mu_K}
\le e^\alpha,\qquad
\alpha=2(s-K)z+2f/N.
```

Indeed the mass ratios telescope. This saves one level factor by
bypassing `card_sq_mul_mass_mul_prod_le` for this comparison only,
and avoiding $N^K-1\le N^K$ in the numerator. The compact
[`FillingAdmissible`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingAdmissible.lean#L46-L81)
already budgets one level error $2f/N$. We need the value before
the final rounding there too.

**Energy.** In [`EnergyEstimate`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/EnergyEstimate.lean#L293-L345)
use the separate scaled Siegel inequality above at `h_const` and
keep $(1+x)^f$ in `h_mass`. The proof of `h_error` uses the decay
estimate and the identity moment separately. It still costs $x$ in
the same units. Combining the [two sums](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/EnergyEstimate.lean#L596-L615)
and then [all finite partial sums](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/EnergyEstimate.lean#L631-L681)
gives the following factor on $M_0$ after cancellation of the
squared unipotent covolume.

```math
L=(1+z)\big(e^\alpha(1+x)^f(1+z)+x\big)
\le e^{(5f+3)x}.
```

Here $\alpha\le4fx$ since $s-K\le f$. Bound the additive $x$
by an additional factor $1+x$ on the term at least one.
The [open comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L270-L299)
uses the identity moment at most $M_0$, so the open factor is at most
$(\sqrt L+b^{-15})^2\le e^{(5f+5)x}\le1+12fx$, using $f\ge5$
and $6fx\le1$. Adding §3 gives the second-moment excess
$\nu\le16fx$ in $D\Theta(G)\le |G|(1+\nu)n^2$, by cancellation
of degree and mass.

**Conditional missing share.** Write $r=\dim R$, $\rho=1-r/n$ for
the restricted source and take $\varepsilon$ such that
$`\|PB P_V\|_{\mathrm{HS}}^2\ge\dim V-\varepsilon n`$ for every
subspace $V$ of the source with projection $P_V$. Keep the
[projection estimates](overlap-audit.md#8-keeping-the-dependence-on-the-field-and-the-rank)
for this ramified restriction. In particular use the bad-type tuple
estimate at $10\log b$, the conjugacy shell exponent $3h$, and
the near-subgroup norm error $2b^{-15}$. Their bounds give

```math
\varepsilon\le6b^{-15}+2t+\sqrt{2t b^{-20}}\le2t+fx,
\qquad \rho\le fx.
```

For the last inequality on $\varepsilon$, divide the first and third
terms by $x$ and use $6b^{-5}+\sqrt{2t}\le1$. With the same
[finite projection budget](overlap-audit.md#6-a-finite-budget-for-random-subspaces)
of at most $\lceil 10(D/n)\log b\rceil$ translates, some choice
$\mathcal T$ leaves a fraction of target dimension bounded by

```math
\delta_{\mathcal T}\le 1-\frac{(1-\rho-\varepsilon)^2}{1+\nu}+x
\le 4t+21fx\le4.01t,
```

since $C\ge2sf\ge4000f$. The constant improves on $17t$ by keeping
$f x$ separate from $t$. The power and the translate budget are
unchanged. This remains conditional on transporting the sharper
intermediate arithmetic estimates. Neither version of the upstream
argument needs this improvement for its stated conclusion.
