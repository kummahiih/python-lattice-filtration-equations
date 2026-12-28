# How much of the target can the translates miss?

[Overlapping observations](overlap-information.md) ·
[Weighted incidence](overlap-incidence.md) ·
[Source notes](../neighbors.md#information-from-overlaps)

Later work uses [the rank actually selected](gram-floor.md) and
[separates pairs by unipotent characters](frame-separation.md).
The latter controls intersections, while §6 concerns projections.

Two checks of [PR #383](https://github.com/kummahiih/python-lattice-filtration-equations/pull/383)
lead to stronger bounds under the same mathematical inputs. The first
keeps the two errors separate while selecting translates. The second
counts only nonzero kernel vectors. Sections 1–3 are written arguments.
Section 4 adds a local Lean proof of finite averaging and a conditional
arithmetic refinement. Section 5 separates the constant part of the
incidence matrix. [Sections 6–8](#6-a-finite-budget-for-random-subspaces)
give a finite selection rule, simultaneous bounds at different places
and a conditional error of $b^{-10+o(1)}$ for the arithmetic scales.
The source links pin the shortened Alpöge–Claude development at
`72fead1`. We inspected the statements and proof steps without
rebuilding that project. These calculations supply no analytic estimate
for RH.

[CCXXIV](shared-obstructions.md#5-the-shortened-argument) now combines
the rank and index choices. See also the [separate prime costs](index-allowance.md)
for §4, the [equality criterion](projection-defect.md) for §6 and the
[one-place obstruction and revised constants](fixer-audit.md) for §§5–8.
The compact proof already states a simultaneous fixer bound.

## 1. Restricting the source

Write $n$ for the full source dimension, $r$ for the dimension of
the allowed subspace $R$ and $D$ for the target dimension, all positive.
For a space $W$ already spanned, let $\delta=1-\dim W/D$. For one
translate let $U$ be the preimage of $W$, with $u=\dim U$ and
$m=\dim(R\cap U)$. Its gain is $r-m$ by rank–nullity.

**Check of the original shortcut.** The
[spread theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L332-L364)
gives some translate for each $W$. Write $\rho=1-r/n$. For the same
translate the [restriction argument](overlap-information.md#restrict-first-in-theorem-b)
gives, when $b\gt2$ and $\rho\le b^{-8}$,

```math
\frac mr\le\frac un+\rho
\le 1-\frac\delta2+\frac{3}{16b^2}+b^{-8}
\le 1-\frac\delta2+\frac{3}{8b^2}.
```

The first inequality follows from $m\le u$ and $m/r\le1$.
Thus the [few maps lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L475-L483)
applies with $\varepsilon=1/(4b^2)\lt1/16$.
The [range identity and dimension bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L383-L453)
ensure that the restricted images are the desired ones and $r\gt0$.
This checks the shortcut in place of the loss summed in
[Rubinstein §13, step 4](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=46).

## 2. A sharper estimate for the same budget

**Claim.** With the hypotheses below and $b\ge4$, some set of
translates $T$ satisfies

```math
|T|r\le5D\log(1+2b^2),\qquad
\delta_T\le\frac{19}{b^4}+\frac{1}{b^5}+\frac{2}{b^8},
```

where $\delta_T$ is the share missed by their restricted images.
The second bound improves on $4/b^2$. The leading constant 19 is
sharp for the abstract inputs below. The arithmetic family may have
further structure.

Let a finite group act unitarily on a complex inner product space.
Let $P$ project orthogonally onto an invariant target of dimension $D$.
The maps are $PgB$ for a linear map $B$ from the full source.
Use the [original estimates before rounding up the errors](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L251-L303).
All norms here are Hilbert–Schmidt norms. For every source subspace
$V$ with orthogonal projection $P_V$, and with uniform mean over $g$,

```math
\|PB P_V\|^2\ge\dim V-\varepsilon n,\qquad
D\mathbb E_g\|B^*gB\|^2\le(1+\nu)n^2,
\qquad \varepsilon=5/b^4,\quad \nu=9/b^4.
```

We also need $\rho\le b^{-8}$. Transport $R$ by the
[source coordinate isomorphism](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L310-L330).
Nonzero scale factors leave preimages of subspaces unchanged.

**One step.** For each $g$ take $V=R\cap(PgB)^{-1}W$ and $m_g=\dim V$.
On $V$ the two maps $P_WgB$ and $gPB$ agree, since $P$ commutes
with $g$ and $PgB$ already lands in $W$ there. Hence

```math
m_g-\varepsilon n\le\|PB P_V\|^2
=\|P_W g B P_V\|^2\le\|P_WgB\|^2.
```

The [projection inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L263-L326)
bounds the mean of the last term by
$n\sqrt{(1-\delta)(1+\nu)}\le n(1-\delta/2+\nu/2)$.
Subtract from $r$ after accounting for $\varepsilon n$. The mean gain is

```math
\mathbb E_g(r-m_g)\ge\frac n2(\delta-\lambda),
\qquad \lambda=2\varepsilon+\nu+2\rho.
```

One can instead bound the full preimage first and use $m_g\le u_g$.
The [local Lean lemma](../lean/LatticeFiltration/ObservationRecovery.lean)
`Observations.restricted_gain` checks this arithmetic implication
for a single map with a supplied rational bound after clearing
denominators. The projection and averaging arguments are separate.

**Iteration.** Put $a=n/(2D)$. The next missing share has mean at
most $\delta-a(\delta-\lambda)$ and never exceeds $\delta$.
For $\delta\ge\lambda$ use $1-a\le e^{-a}$ in the first bound.
For $\delta\lt\lambda$ use the second. Both give

```math
\mathbb E(\delta_{j+1}\mid W_j)
\le\lambda+e^{-a}(\delta_j-\lambda).
```

Choosing a translate of at least mean gain works deterministically.
Independent uniform draws also give $\mathbb E\delta_k\le\lambda+e^{-ak}$
by iteration from $\delta_0=1$. Duplicates can be discarded. Take
$k=\lceil(2D/n)\log(b^5)\rceil$. This proves the claimed error.
For the budget, at $W=0$ the mean gain is at least $n/3$ since
$\lambda\le1/3$, so $n\le3D$. Therefore

```math
kr\le kn\le D(10\log b+3)\le5D\log(1+2b^2),
```

using $e^3\lt 2^5$.

**Why 19?** If $W$ spans all restricted images then $m_g=r$ for every
$g$. Before applying the arithmetic–geometric mean inequality we
get $1-\rho-\varepsilon\le\sqrt{(1-\delta)(1+\nu)}$.
Thus even with every translate the bound on the missing share is
$1-(1-\rho-\varepsilon)^2/(1+\nu)$.

Equality can occur for $\rho=0$. For integral $b\ge4$ use the trivial group, $P=I$,
$R$ the full source and $B$ a coordinate inclusion scaled by
$\sqrt{1-5/b^4}$. Set $t=b^4$, $n=(t-5)^2$ and $D=t(t+9)$.
The near-isometry inequality holds because $\dim V\le n$.
The second moment holds with equality. All translates have the same
image, so the missing share stays $(19t-25)/(t(t+9))$ forever.
Multiplying by $b^4$ gives a limit of 19. This example tests the two
inequalities alone. It does not model the automorphic data.

```pycon
>>> from fractions import Fraction as F
>>> for b in (4, 10, 100):
...     t = b**4
...     n, D = (t-5)**2, t*(t+9)
...     assert D*n*(1-F(5,t))**2 == (1+F(9,t))*n**2
...     assert F(D-n,D) == F(19*t-25, t*(t+9))

```

## 3. Count the nonzero kernel vectors

Use the [incidence proof's notation and hypotheses](overlap-incidence.md#recover-the-singular-minor-bound)
for the [positive type lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/PositiveType.lean#L148-L211).
Here $m,n$ are matrix dimensions, $Q=q^m$, $M=\Theta(G)$ and
$d_s=\dim\ker Z_s$.

**Check of the operator step.** On each nonzero scalar class the
Gram matrix of the normalized incidence rows has entries $q^n/(q-1)$. The block
at zero is $q^n$ and cross-block entries vanish. Thus its largest
eigenvalue is $q^n$. The local lemmas `incidence_dot` and
`incidence_orthogonal` check the integer dot product and the
orthogonality implication given the incidence counts. Deriving these
counts over a field and taking the operator norm remain paper steps.

In the two orbit sums the equal-point pairs
are counted by the stabilizers for the inverse transpose and ordinary
actions respectively. Positive type and the stabilizer bounds give
squared norms at most $|G|Y$ on each side, even when an image vanishes. Cauchy–Schwarz
then gives the required $q^{n/2}Y$ bound per nonzero pair after
division by $|G|$. This replaces the character argument **for the
determinant estimate**. It does not recover the preceding lemma for
a specified character. Right and left nullities agree for a square matrix.

**Remove both axes exactly.** For fixed $v\ne0$ the sum of
$h(y^TZ_sv)$ over $y\ne0$ is $Q-1$ when $Z_sv=0$ and $-1$ otherwise.
Thus summing over nonzero $v$ gives $Q(q^{d_s}-1)-(Q-1)$.
Apply the bound to just the $(Q-1)^2$ pairs, with nonnegative weights.
For every integer $j\ge1$ this gives

```math
(q^j-1)\Theta(d_s\ge j)
\le\sum_s\Theta(s)(q^{d_s}-1)
\le(1-Q^{-1})M+\frac{(Q-1)^2}{Q}q^{n/2}Y.
```

At $j=1$ add at most $M$ to recover the original bound for
$q\Theta(d_s\ge1)$. In the [leading minor application](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L327-L390),
$Qq^{n/2}Y\le M$ gives $2M/(q-1)$ for the singular weight, improving
on $3M/q$ when $q\gt3$.

The same calculation allows uneven stabilizer weights. Write
$Y_1(y)$ and $Y_0(v)$ for the two actual stabilizer weights.
Cauchy–Schwarz uses their geometric mean for each pair.
Consequently one may replace $(Q-1)^2Y$ in the bound by

```math
\left(\sum_{y\ne0}\sqrt{Y_1(y)}\right)
\left(\sum_{v\ne0}\sqrt{Y_0(v)}\right).
```

Check $G=\mathrm{GL}_2(\mathbb F_3)$, $A_0=A_1=(1,0)^T$.
Give weight one to determinant-one matrices and zero to the rest.
This has positive type because the Gram vectors are the unit
coordinate vectors indexed by the determinant. The two stabilizers
respectively fix the first column and first row of the identity.

```pycon
>>> from itertools import product
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> def det(g):
...     a,b,c,d = g
...     return (a*d-b*c) % 3
>>> group = [g for g in product(range(3), repeat=4) if det(g)]
>>> C = Frame(group).C
>>> weight = C(*(g for g in group if det(g) == 1))
>>> def mass(test):
...     S = C(*(g for g in group if test(g)))
...     return len((weight - (weight - S)).sources)
>>> M = len(weight.sources)
>>> M, mass(lambda g: g[::2] == (1,0)), mass(lambda g: g[:2] == (1,0))
(24, 3, 3)
>>> singular = mass(lambda g: g[0] == 0)
>>> def h(t): return F(3*(t % 3 == 0)-1, 2)
>>> sums = [sum(h(g[0]*y*v) for g in weight.sources)
...         for y,v in product((1,2), repeat=2)]
>>> singular, sum(sums) == 3*2*singular - 2*M, max(map(abs,sums)) <= 3*3
(6, True, True)

```

## 4. What the arithmetic adds

The scaled inclusion from §2 fails an earlier test. There
$\|B^*B-I\|^2/n=25/b^8$. The [identity estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L468-L507)
requires at most $1/b^{12}$. The distinction is between the map
*before* projecting to the good forms and its projection.

Here is a stronger **conditional** calculation for the arithmetic
setting. With the inputs below, for $b\ge1000$ the same budget gives

```math
|T|r\le5D\log(1+2b^2),\qquad \delta_T\le21/b^9.
```

We use earlier inequalities inside the pinned proofs, including
the two bounds just before rounding $2^{-\varrho}$ up to $b^{-6}$.
The final two statements quoted in §2 alone cannot give this conclusion.
The estimates below are a paper derivation, without modifying or
rebuilding the external project.

### A reusable estimate on the missing directions

Retain the spaces, group and maps of §2. Use nonnegative errors

```math
\|B^*B-I\|\le\tau\sqrt n,\qquad
\|(I-P)B\|^2\le(\varepsilon-\tau)n,\qquad
D\mathbb E_g\|B^*gB\|^2\le(1+\nu)n^2.
```

Set $A=\mathbb E_g[gBB^\ast g^\ast]$. Averaging over two independent
group elements and taking traces gives
$\|A\|^2=\mathbb E_g\|B^*gB\|^2$. The first two inputs give
$\mathrm{tr}(PA)=\|PB\|^2\ge(1-\varepsilon)n$ by pairing
$B^*B-I$ with the identity. Subtract the uniform operator on the target.

```math
\|A-(n/D)P\|^2\le(n^2/D)(\nu+2\varepsilon).
```

Let $Q$ project onto the missing part of the target, orthogonal
to the current span. Its squared norm is $D\delta$. Pairing with
$Q$ now gives an error proportional to $\sqrt\delta$.

```math
\mathbb E_g\|QgB\|^2=\mathrm{tr}(QA)
\ge n(\delta-\sigma\sqrt\delta),\qquad
\sigma=\sqrt{\nu+2\varepsilon}.
```

For each $g$ let $J$ project onto the orthogonal complement of
$\ker(QgB)$ in the full source. Then $QgB=QgBJ$ and

```math
\|QgB\|^2\le\|BJ\|^2
=\mathrm{rank}(J)+\mathrm{tr}((B^*B-I)J)
\le\mathrm{rank}(QgB)+\tau n.
```

Restriction to $R$ costs at most $\rho n$ in this rank.
Thus the mean gain divided by $n$ is at least
$\max(0,\delta-\sigma\sqrt\delta-\eta)$ for $\eta=\rho+\tau$.

Take any $p\in(0,1)$ with $p(p-\sigma)\ge\eta$ and
$2a=\min(1,n/D)$. For $\sqrt\delta\ge p$ we can absorb $\eta$
into $(p-\sigma)\sqrt\delta$. Below $p$ use nonnegative gain.
Sample each new translate uniformly and independently. For each
history the next missing share $\delta'$ therefore satisfies

```math
\mathbb E(\delta'\mid W)\le(1-2a)\delta+2ap\sqrt\delta.
```

For any $u\gt0$ use $2u\sqrt\delta\le\delta+u^2$. After multiplying
by $u$ the right side is bounded by
$((1-2a)u+ap)\delta+apu^2$. If $\mathbb E\delta\le u^2$, averaging
and cancelling $u$ yields

```math
\mathbb E\delta'\le(1-2a)u^2+2apu
\le((1-a)u+ap)^2.
```

Starting at $u=1$ gives $\mathbb E\delta_k\le(p+(1-a)^k(1-p))^2$.
Some sequence attains at most this mean. Repeated translates can
be deleted from its span.

The [local Lean model](../lean/LatticeFiltration/ConditionalOverlap.lean)
uses nonempty lists of successors with equal weight per entry.
A state can include the entire history. In the namespace
`LatticeFiltration.ConditionalOverlap.Kernel`, `tower` averages
conditional means. `conditional` and `geometric` prove the affine
iteration of §2 with a supplied multiplier $c$ between
$\max(0,1-a)$ and 1. `square_bound` proves the last iteration from
the inequality for all positive $u$. `exists_le_expect` produces
a reachable state at or below the mean. These are rational results.
The operator estimates, real parameters and logarithms are separate.

### Tracing the arithmetic inputs

Write $x=1/b$. We will use $\rho\le x^9$, $\tau=2x^{15}$,
$\varepsilon=4x^9$ and $\nu=8x^9$. The following checks spell
out where the extra information enters. In source notation use
$h=\varrho+1$ for frame length, $K$ for the source's parameter
`𝔰.k`, $f$ for the number of infinite places, and $s=K+2h-1$
for the matrix size. These differ from the dimensions $n,r,D$.
The source writes $\mathcal D_{\mathrm{main}}$ for $n^2$ divided
by the product of the Bessel degree and the mass. Its identity
second moment is $n$ times the order of the reduced Bessel subgroup.

**Restriction and mass at the identity.** The
[parameter bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Setup.lean#L89-L146)
give $2000h\le K\le f$, $200f\le b^{1/1000}$ (the root discriminant
is at least one), and $p_i\ge b^{10}$ for both primes.
The [level](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Sizes.lean#L204-L207)
$N$ exceeds the primes, so
[restriction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L942-L960)
costs at most $f/(N-1)\le x^9$.

Let $X_i$ be the complementary central idempotent at prime $i$,
with coefficients $c_i(t)$ in its group algebra. Its identity
coefficient $d_i=c_i(1)$ equals $\sum_t|c_i(t)|^2$ by
[self-adjoint idempotence](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L680-L689).
The [bound before rounding](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L218-L237)
is $d_i\le f(1+q_2+2s)/p_i+x^9$. Since
[the lift bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean#L590-L600)
gives $q_2\le b^{1/9}$ and $s\le2f$, the numerator is at most
$6b^{1/1000+1/9}/200\le b/2$. Thus $d_0+d_1\le3x^9$.

**Bad projections.** In the [local mass integral](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/FiniteShells.lean#L685-L698)
use exponent $h$ as in the
[conjugacy calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L930-L960).
On the chosen places and their conjugates we can use $b^9$ for
the parameter called $Q$ there. The
[nonunit volume and modulus bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/FixedLines.lean#L325-L357)
give precisely its hypothesis. The rank requirement
$h+2\cdot10^9h^4\le K$ is unchanged. For the compact group of
integral points of volume $v\ge2^{-h}$, cancellation of the
congruence volume now gives the following bound on the
[conjugacy average](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L991-L1022) $\psi$.

```math
\sum_g|\psi(g)|^2\le1+x^{9h}/v\le1+x^{16}.
```

Indeed $h\ge2$ and $2x^9\le x^8$. The identity already
contributes one. Away from the identity the two factor subgroups
are disjoint. In the [two trace sums](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L1040-L1074)
bound the identity parts separately and apply Cauchy–Schwarz once
to the combined remaining entries. After division by $n$ the
total is at most $3x^9+\sqrt{3x^9\cdot x^{16}}$.

The [near-subgroup calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/SquareExpansion.lean#L677-L693)
bounds the square root of the error sum by $2x^{15}$ times the
square root of the identity second moment, before squaring and
rounding. The [identity argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L480-L507)
and the [contraction by each idempotent](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L607-L664)
both divide the squared estimate by the subgroup order. This gives
$\tau=2x^{15}$ and the same error times $\sqrt n$ in the norm of
each remainder operator. Its trace divided by $n$ costs at most
$\tau$. By the [trace decomposition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L1121-L1159)
and the [product projection inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean#L1194-L1210),

```math
\tau+\|(I-P)B\|^2/n
\le 3\tau+3x^9+\sqrt{3x^{25}}\le4x^9.
```

**Second moment.** Here one must distinguish the actual arithmetic
data from the weaker interface `Filling`. With $z=2^{-\varrho}$,
the latter only requires $z\le x^6$. The
[logarithmic lower bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/FillingData.lean#L448-L455)
on $2^\varrho$ for the actual data gives $z\le x^{10}$. Two
factors in the open part can retain $1+z$.

1. For the [Siegel estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/SiegelTopBound.lean#L423-L448)
   the ideal zeta factor is bounded by $1+z$. This factor multiplies
   the [sphere integral](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/SiegelTopBound.lean#L792-L812)
   and passes through the [normalization](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/SiegelTopBound.lean#L935-L966)
   unchanged.
2. At the [bottom of the sieve](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/FiniteSieveSystem.lean#L64-L85)
   the upper bound on the volume plus the shell error is
   $1+2\cdot2^{-h}=1+z$. Keep the same
   [comparison with the fixer](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/FiniteSieveSystem.lean#L165-L203).
   With $j$ places fixed, the resulting mass bound is
   $(1+z)b^{-6Kj}$. The [sieve theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/GlobalSieve.lean#L1145-L1164)
   takes this mass as a parameter. Its error term is independent of it.

Thus with $C_j=b^{-6Kj}\mathcal D_{\mathrm{main}}$, the
[coefficient calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/EnergyEstimate.lean#L293-L345)
bounds the open link contribution, after dividing by the squared
unipotent covolume, by $L C_j$ where

```math
L=(1+x^{10})\big((1+x^9)^2(1+x^{10})+x^{10}\big)\le1+3x^9.
```

Here the two $1+x^9$ factors bound the scaled Siegel constant
and the product over infinite places. The additive $x^{10}$
bounds the decay term separately. For the inequality, expand the
polynomial. After $1+2x^9$ the coefficients sum to 15 and their
degrees are at least ten. The [passage to link sums](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/EnergyEstimate.lean#L631-L681)
uses this one common bound on every finite partial sum.

At each of $j$ selected places above the first prime, choose
one frame vector or covector. For the weight $\|B^*gB\|^2$,
[maximize](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L449-L513)
the mass of the common stabilizer (the fixer) times $b^{6Kj}$
over all such choices, including the empty set. If every place
is selected, its mass is already at most $C_j$. Otherwise the
[open part](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L270-L299)
has mass at most $(\sqrt L+x^{15})^2C_j\le(1+4x^9)C_j$,
since the identity second moment is at most $C_j$.
Adding one vector at a remaining place shows that each stabilizer
there has at most $b^{-6K}$ of the current mass. A non-open element
has a vanishing leading minor of size below $h$ at that place.
By §3 and the
[prime power bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L305-L339),
the non-open share is at most $2h/(p_0-1)\le3x^9$ by a union
bound. Hence the fixer mass is at most

```math
\frac{1+4x^9}{1-3x^9} C_j\le(1+8x^9) C_j.
```

Comparing to the empty set of places cancels $b^{-6Kj}$.
The [dimension calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L283-L303)
cancels the common degree and mass factors, giving $\nu=8x^9$.

### Closing the estimate

Now $\sigma\le4x^{9/2}$ and $\eta\le2x^9$, so
$p=(9/2)x^{9/2}$ works. Take
$k=\lceil10\log b\max(1,D/n)\rceil$.
Then $(1-a)^k\le e^{-ak}\le x^5$ and

```math
\mathbb E\delta_k\le (9/2+\sqrt x)^2x^9\le21x^9.
```

For the budget, $\|PB\|^2\ge(1-\varepsilon)n$ and the rank
comparison with $Q=P$ gives $\|PB\|^2\le D+\tau n$. Thus
$n\le D/(1-5x^9)$. Consequently

```math
kr\le kn\le D\frac{10\log b+1}{1-5x^9}
\le D(10\log b+3)\le5D\log(1+2b^2).
```

The penultimate inequality follows from $\log b\le b$ and
$b\ge1000$. Neither the power nor the constant is claimed optimal.
The key remaining formal check is to carry the parameter $z$ through
the two separate estimates in the upstream setting.

## 5. Removing the constant part of incidence

There is another improvement to §3 when both frame matrices
are injective and $n\ge1$. Put $B_0=q^n-1$, now using the
matrix dimensions of §3. Delete the zero row and column of the
normalized incidence matrix. The remaining matrix has every
row and column sum equal to $-1$ and norm at most $q^{n/2}$.
For fixed nonzero $y,v$, the two lists of
[orbit sums](overlap-incidence.md#recover-the-singular-minor-bound)
both sum to $U=\sum_a u_a$, with $\|U\|^2=|G|M$.
Subtract $U/B_0$ from each entry in both lists. The squared
norms drop from $|G|Y_i$ to $|G|(Y_i-M/B_0)$.
The constant parts contribute $-|G|M/B_0$ to the bilinear sum
and both mixed terms vanish. Consequently

```math
\left|\sum_s\Theta(s)h(y^TZ_sv)+M/B_0\right|
\le q^{n/2}\sqrt{(Y_1(y)-M/B_0)(Y_0(v)-M/B_0)}.
```

So in §3 replace the two stabilizer weights inside the square
roots by their excesses over $M/B_0$. Replace the first term
$(1-Q^{-1})M$ by $(Q-1)(q^n-Q)M/(QB_0)$.
If a frame has a kernel, the corresponding orbit may be zero
and this deletion would be invalid.

For uniform weight and transitive action on nonzero vectors
(and on nonzero covectors), the excesses vanish. Check every
invertible four-by-four binary matrix, using its first two
columns and first two rows. Bits encode coordinates, starting
with the low bit. Count nonzero kernel vectors directly, then
check all nine signed incidence sums independently.

```pycon
>>> from collections import Counter
>>> def independent(columns):
...     span = {0}
...     for x in columns:
...         if x in span:
...             return False
...         span |= {a ^ x for a in span}
...     return True
>>> matrices = [g for g in product(range(1, 16), repeat=4) if independent(g)]
>>> def images(g):
...     a, b = g[:2]
...     return (a, b, a ^ b)
>>> hist = Counter(sum((z & 3) == 0 for z in images(g)) for g in matrices)
>>> len(matrices), sorted(hist.items())  # (nonzero kernel vectors, matrices)
(20160, [(0, 9216), (1, 10368), (3, 576)])
>>> sum(k*c for k,c in hist.items()) == F(3*(16-4), 4*15)*len(matrices)
True
>>> first_sums = [sum((-1)**((images(g)[v] & y).bit_count()) for g in matrices)
...               for y in range(1, 4) for v in range(3)]
>>> set(first_sums)
{-1344}

```

Here $-1344=-20160/15$. The equality determines a weighted sum
of the two positive nullity counts. To separate them, count ordered
independent pairs of kernel vectors.

### All nullities from ordered frames

Continue with injective frames and $0\le j\le m$. Let
$F_j(d)=\prod_{i=0}^{j-1}(q^d-q^i)$ count ordered independent
$j$-tuples in dimension $d$. It vanishes when $j\gt d$. Write
$C(j,t)$ for the number of $t$-dimensional subspaces in dimension
$j$. Define the following two sums, where $Y,V$ run over full
column rank $m$ by $j$ matrices.

```math
K_j=\sum_s\Theta(s)F_j(d_s),\qquad
H_j=\sum_{Y,V}\sum_s\Theta(s)h(\mathrm{tr}(Y^T Z_s V)).
```

For $j=0$ both sums are $M$. The relation is triangular.

```math
Q^j K_j=\sum_{t=0}^j C(j,t)\frac{F_j(m)}{F_t(m)}H_t.
```

Indeed, keep $V$ independent and first allow **all** $Y$.
Summing over $Y$ gives $Q^j$ for $Z_sV=0$ and zero otherwise.
For the terms of rank $t$, fix a basis matrix $C$ of their row
space and write $Y=Y'C$. The trace now pairs $Y'$ with $Z_s V C^T$.
Each $Y'$ is an independent $t$-frame. Each independent $t$-frame
$VC^T$ occurs equally often since a basis of the image of $C^T$
can be extended to a basis of the domain. This gives the displayed
ratio. Knowing all $K_j$ determines all the nullity weights by
back substitution, since $F_j(j)\gt0$.

This is related to the classical rank distribution transform of
[Delsarte](https://doi.org/10.1016/0097-3165(78)90015-8).
For comparison, take a uniform probability distribution on a linear
space of square matrices $Z$ in the triangular identity. Each
matrix $YV^T$ of rank $t$ occurs $F_t(t)$ times, once for each basis
of its column space. The mean of $h$ is one if the trace pairing
with every $Z$ vanishes and zero otherwise. Thus $H_t/F_t(t)$
counts matrices of rank $t$ in the orthogonal space. Also
$K_j/F_j(j)$ is the mean number of $j$-subspaces of the kernel.
Dividing through by $F_j(j)$ gives the square-matrix case of
[Ravagnani, Theorem 31](https://arxiv.org/pdf/1410.1333#page=9)
since $C(j,t)C(m,j)/C(m,t)=C(m-t,j-t)$ by counting flags.
The application here retains general weights and uses the two
group actions to bound the sums.

For bounds, apply the same incidence matrix to the $nj$ entries
of a tuple. Restrict its rows and columns to independent frames
in dimension $n$. The norm is at most $q^{nj/2}$. The row and
column sums are the same constant $s_j$ by transitivity of the
full general linear group, with the dual action on the other side.
One has $s_0=1$ and $\sum_{t=0}^j C(j,t)s_t=0$ for $j\gt0$ by
summing over all rows against one independent frame and splitting
by row space as above. In particular $s_1=-1$ and $s_2=q$.

Let $Y_{1,j}(Y),Y_{0,j}(V)$ be the weights of the stabilizers
fixing **all** the columns of $A_1Y$ and
$A_0V$, under the two actions of §3. Put $B_j=F_j(n)$ and
$S_{i,j}=\sum_U\sqrt{Y_{i,j}(U)-M/B_j}$ over independent
$j$-frames in dimension $m$. Subtracting the constant parts exactly
as above gives

```math
\left| H_j-s_j F_j(m)^2 M/B_j\right|\le q^{nj/2} S_{1,j} S_{0,j}.
```

The usefulness of this bound depends on the simultaneous stabilizer
weights. Bounds for individual vectors alone may be too weak.
For uniform weight on the full group all the excesses vanish.
Check $j=2$ on the same matrices. A two-frame is an ordered pair
of distinct nonzero vectors in the binary plane.

```pycon
>>> frames = [(a,b) for a,b in product(range(1,4), repeat=2) if a != b]
>>> def pair_sum(g):
...     w = images(g)
...     return sum((-1)**((w[v-1] & y).bit_count() + (w[u-1] & z).bit_count())
...                for v,u in frames for y,z in frames)
>>> H2 = sum(map(pair_sum, matrices))
>>> H2, F(2 * len(frames)**2 * len(matrices), 15*14)
(6912, Fraction(6912, 1))
>>> H1 = sum(first_sums)
>>> K2 = F(6*len(matrices) + 3*2*H1 + H2, 4**2)
>>> K2 / 6 == hist[3]
True

```

The next arithmetic question is whether the choice of a maximizing
fixer also controls simultaneous stabilizers strongly enough to make
the higher estimates useful.

## 6. A finite budget for random subspaces

[CCXXIII](primitive-slopes.md) · [Local Lean model](../lean/LatticeFiltration/ProjectionBudget.lean) ·
[Independent exact checks](../tests/test_projection_budget.py)

**28 December 2026.** The [shortened development](https://github.com/lsernau/grh-lean/commits/main/)
still has head `72fead102f66` and [Rubinstein's outline](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)
still lists v1.5.15. We checked the readable source again. Sections
6–8 give a different selection proof and a stronger **conditional**
arithmetic bound. We have not built a modified upstream development.

Imagine one axis for each pair of states with different targets. A test
covers the axes of the pairs it separates. If a random test covers axis
$i$ with probability $a_i$, then $k$ independent draws leave
$\sum_i(1-a_i)^k$ unresolved pairs in expectation. What survives when
the tests provide subspaces in arbitrary directions?

**Proposition.** Draw a subspace $V$ of a $D$-dimensional inner product
space from a finite distribution. With each draw take a positive
semidefinite contraction $C$ supported on $V$, for instance its
orthogonal projector. Write $A=\mathbb E C$, $H=I-A$, $T=\mathrm{tr}(A)$
and $U=\mathrm{tr}(A^2)$. If $T\gt0$ and $U/T\le q\le1$, the dimension
$D_k$ missed by the span of $k$ independent draws satisfies

```math
\mathbb E D_k\le\mathrm{tr}(H^k)
\le D-\frac{T}{q}\left(1-(1-q)^k\right).
```

Both bounds are equalities for a uniformly chosen coordinate axis
among $m$ of the $D$ axes with $q=1/m$ and $C$ the projector.

**Elementary proof and selection rule.** Let $Q$ be the orthogonal
projector onto the current missing space. After the next draw, $Q-Q'$
projects onto $QV$. Hence $QCQ\le Q-Q'$. With $j$ draws left after
this one, the conditional mean of $\mathrm{tr}(Q'H^j)$ is at most

```math
\mathrm{tr}(QHQH^j)\le\mathrm{tr}(QH^{j+1}).
```

In an eigenbasis of $H$ with eigenvalues $u_i$, use $Q^2=Q$.
The right trace minus the left trace is exactly

```math
\sum_{i\lt l}|Q_{il}|^2(u_i-u_l)(u_i^j-u_l^j)\ge0.
```

Iterate from $Q=I$ to $j=0$. Choosing the next subspace minimizing
$\mathrm{tr}(Q'H^j)$ gives the same guarantee deterministically.
For the second inequality let $a_i=1-u_i$. The function
$F(a)=\sum_{j=0}^{k-1}(1-a)^j$ is convex and nonincreasing on $[0,1]$.
Average it with weights $a_i/T$. Then
$D-\mathrm{tr}(H^k)\ge T F(U/T)\ge T F(q)$.

The first bound for projectors also follows from
[Tropp, Lemma 3.4](https://arxiv.org/pdf/1004.4389#page=11).
Apply it to $k$ independent projectors with parameter $-t$. The
upper bound is $\mathrm{tr}((I-(1-e^{-t})A)^k)$. As $t$ tends to
infinity the trace exponential of the sum counts its kernel.
The elementary proof gives a score for every possible next draw.
[Lean](../lean/LatticeFiltration/ProjectionBudget.lean) checks the
paired inequality, finite iteration and two-moment bound for rational
data, given the scalar comparison with the compressed operator.

Even the entire mean projector can lose information. In the plane
draw uniformly from the two axes, or uniformly from both axes and
both diagonals. Both mean projectors equal $I/2$. Two draws miss a
dimension precisely when they pick the same line, with probabilities
$1/2$ and $1/4$ respectively.

### Applying the bound to translates

Use the hypotheses of §2 with $\lambda=1-\rho-\varepsilon\ge1/2$.
Set $L=PB|_R$. Cap each eigenvalue of $LL^\ast$ at one and translate
the resulting operator by $g$. This gives $C$ supported on $gL(R)$.
The total deficit below one among the $r$ eigenvalues of $L^\ast L$ is
at most $\varepsilon n$ by applying §2 to their deficient eigenspace.
Thus $T\ge r-\varepsilon n=\lambda n$. Moreover
$A\le P\mathbb E_g[gBB^\ast g^\ast]P$. By eigenvalue monotonicity,
contractivity of compression and the trace identity in §4,
$U\le(1+\nu)n^2/D$.

Use $q=\min(1,(1+\nu)n/(\lambda D))$ and
$k=\lceil10(D/n)\log b\rceil$. If $q=1$ the first draw already
gives mean dimension at least $\lambda n\ge\lambda^2 D/(1+\nu)$.
Otherwise $kq\ge10\log b$. In both cases some set of translates
$\mathcal T$ satisfies

```math
\delta_{\mathcal T}\le 1-\frac{\lambda^2}{1+\nu}+b^{-10},
\qquad
|\mathcal T|r\le kr\le D(10\log b+2)\le5D\log(1+2b^2),
```

since $\lambda n\le T\le D$. The first two terms are exactly the
all-translates bound from §2. Under §4's inputs alone this gives
$18/b^9+1/b^{10}$, since $\varepsilon+\rho\le5/b^9$ and
$\nu\le8/b^9$. Indeed the first two norm estimates in §4 imply
§2's subspace estimate by pairing $B^\ast B-I$ with the subspace
projector and subtracting the entire loss outside the target.

## 7. Simultaneous stabilizers at different places

There is a useful distinction between fixing two columns at one place
and fixing one column at each of two places. Retain the arithmetic
notation of §4, with matrix size $s$, $q=p_0$ and $h$ frame vectors.
Write $M_\star=(1+9/b^4)\mathcal D_{\mathrm{main}}$. The original
[maximization and bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L449-L513)
give, for any set $J$ of **distinct** chosen places above $p_0$,

```math
\Theta(\mathrm{Fix}(J))
\le M_\star b^{-6K|J|}.
```

Here $\mathrm{Fix}(J)$ fixes one specified nonzero linear combination
of the frame vectors or of the frame covectors at each place in $J$.
Use the original second moment weight $\Theta$. Indeed the proof bounds the
maximum of the left side times $b^{6K|J|}$. Compare with that maximum
for arbitrary $J$, extending the choices arbitrarily elsewhere. The
published theorem uses only the comparison for $J$ empty.

**Consequence.** Specify a positive leading minor size $m_i\lt h$
at each of $a$ distinct places. Write $d_i$ for the nullities. For
positive integers $j_i$,

```math
\Theta(d_i\ge j_i\text{ for every }i)
\le M_\star\prod_i\frac{2}{q^{j_i}-1}.
```

To see this, put $Q_i=q^{m_i}$. Section 3 expresses $q^{d_i}-1$ as
$1-1/Q_i$ plus $1/Q_i$ times a sum of $(Q_i-1)^2$ incidence entries.
Multiply over all places. For any subset $J$ taking incidence entries,
apply the [orbit-sum proof](overlap-incidence.md#recover-the-singular-minor-bound)
to the **tuple** of points, one at each place in $J$. The pairing
matrix is the tensor product of the individual incidence matrices,
with norm $q^{s|J|/2}$. The stabilizers on each side are simultaneous
fixers by the [vector and form identifications](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L345-L381).
Thus the absolute value of each weighted sum of products is at most
$M_\star(q^{s/2}b^{-6K})^{|J|}$, also valid for $J$ empty. Summing gives

```math
\sum_g\Theta(g)\prod_i(q^{d_i(g)}-1)
\le M_\star\prod_i\left(1-Q_i^{-1}+
\frac{(Q_i-1)^2}{Q_i}q^{s/2}b^{-6K}\right)\le 2^a M_\star
```

by the [prime power estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L305-L320).
Nonnegativity gives the claim without independence across places.

An element is [non-open](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Climbing.lean#L268-L276)
only if **every** chosen place above $p_0$ has some singular minor.
A union bound over the choices therefore gives non-open mass at most
$M_\star(2h/(q-1))^f$. This lets us sharpen just the open estimate
for the whole group. We can keep the old estimates for all nonempty
fixers.

**Why simultaneous estimates matter.** Use the group and the
incidence function $h$ of §3. Give weight one to pairs $(g,\pm g)$
and zero to all other pairs. This is a subgroup indicator, hence a
positive type weight by taking coordinate vectors of left cosets.

```pycon
>>> joint = [(g, tuple(sign*x % 3 for x in g)) for g in group for sign in (1, -1)]
>>> len(joint), sum(g[::2] == (1,0) for g,u in joint)
(96, 12)
>>> sum(g[::2] == u[::2] == (1,0) for g,u in joint)
6
>>> sum(g[:2] == u[:2] == (1,0) for g,u in joint)
6
>>> sum(h(g[0])*h(u[0]) for g,u in joint)
Fraction(42, 1)

```

The tensor estimate gives $42\le 9\cdot6$. Multiplying the marginal
shares would give the false bound $9\cdot 12^2/96=13.5$.

**Why the same proof stops at one place.** On $`\mathrm{GL}_s(\mathbb F_q)`$
give weight one to multiplication maps by nonzero elements of
$`\mathbb F_{q^s}`$ in a field basis and zero elsewhere. This subgroup
indicator again has positive type. Only the identity in the subgroup
fixes any prescribed nonzero vector or covector, since multiplication by $c-1$ is invertible for
$c\ne1$. The share fixing an entire nonempty frame is consequently
$1/(q^s-1)$, just as for one column. With the prime and rank ranges
of §4 this lies between $b^{-12K}$ and $b^{-6K}$, since
$K\le s\le(1+1/1000)K$. Product weights give multiplicative savings
at distinct places. This example tests the abstract stabilizer
hypotheses. Stronger same-place estimates for the actual weight
remain open.

## 8. Keeping the dependence on the field and the rank

Here is a **conditional** refinement for the actual parameter ranges.
Assume the earlier inputs traced in §4 and the unrounded bounds
specified below. Put

```math
C=1+f(1+q_2+2s),\qquad t=C b^{-10}.
```

Then the budget of §6 suffices for $\delta_{\mathcal T}\le17t$.
In particular $C\le b$ by the numerator estimate in §4. In the actual
scales $C=b^{o(1)}$, so the bound is $b^{-10+o(1)}$. This is a
written implication. The external Lean statements about spread and
second moments by themselves give only the coarser inputs.

**Scales.** Write $X$ for the upstream `D.x` and $B=\log b$.
The [data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L96-L122)
and [size estimates](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Sizes.lean#L120-L157)
give $B^{100}\le X$, $\log X\le B^{1/6}$, $s\le3X^5$,
$X^{11}\le f\le X^{12}$ and $q_2\le X^{33q_0d}$. Even allowing
$q_0,d$ to vary, [both are at most](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L53-L84)
$\log B$. Thus $\log C=O((1+\log^2 B)B^{1/6})=o(B)$.

**Projection.** Use $10B$ in the [tuple bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/BadTypes.lean#L228-L236).
Its condition holds because

```math
2s(2s\log p_i+1)10B\le 4020 X^{10} B^2\le X^{11}\le f.
```

Here $p_i\le b^{11}$ and $B\ge\log 1000$. Each identity coefficient
$d_i$ in §4 is now at most $t$. For the conjugacy estimate there is
a simpler choice. Keep the original $Q=2$ in the
[shell theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/FiniteShells.lean#L693-L698)
and use exponent $3h$, allowed by $3h+2\cdot10^9 h^4\le K$ from
`pow_chain`. In §4's notation this bounds the off-identity sum of
squares by $2^{-3h}/v\le2^{-2h}\le b^{-20}$.
The same trace comparison now gives
$\varepsilon\le 3\tau+2t+\sqrt{2t b^{-20}}\le3t$,
using $\tau=2b^{-15}$. Also $\rho\le f b^{-10}\le t$.

**Two places where the upstream proof rounds.** In the readable
source the field `half_pow_le_inv_pow_six` is used for these
two comparisons. The similarly named locals obtained from `pow_chain`
are integer rank bounds. The following replacements keep
$z=2^{-\varrho}$ as a real quantity through the open estimate.

- In [`SiegelTopBound`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/SiegelTopBound.lean#L430-L447),
  omitting the rewrite at line 437 leaves exactly the conclusion of
  [`idealZeta_intAdeles_pow_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Mass.lean#L420-L425)
  with power one. Use `ENNReal.ofReal (1 + z)` through
  `siegel_constant_eq` and the sphere bound, then $1+z$ in the
  real bound after `toReal_mono`.
- In [`FiniteSieveSystem`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/FiniteSieveSystem.lean#L72-L85),
  keep only `h_main_term` at line 80. The last equality already gives
  `ENNReal.ofReal (1 + z)`. Use the same factor in
  `norm_floorForm_zero_div_massRatio_le` and its two existential
  consequences, with zero places fixed. The real parameter `mass_T`
  in [`sieve`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/GlobalSieve.lean#L1145-L1164)
  then receives $1+z$.

These substitutions give the two factors in `h_siegel` and
`h_sieve` of [`EnergyEstimate`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/EnergyEstimate.lean#L596-L614).
Use $z\le b^{-10}$ from the actual data only at this stage.
One more factor must change to improve the power. The [sphere mass
ratios](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FrameMass.lean#L217-L278)
cost at most $2(s-K)z$ in the logarithm, plus
$4f/N$ from the
[level factor](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FrameMass.lean#L40-L61).
Use their exponential in place of $1+b^{-9}$ in the
[scaled Siegel bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FillingAdmissible.lean#L452-L587).
The transfer there only multiplies by nonnegative factors and replaces
$N^K-1$ by $N^K$ in an upper bound. Including $(1+b^{-10})^f$,
the total log cost is at most $7f b^{-10}\le t$, since $s-K\le f$
and $C\ge7f$.

**Conclusion.** Since $t\le b^{-9}\le1/1000$, the combined factor
is at most $e^t\le1+2t$. Including both $1+z$ factors and the
unchanged additive decay error in §4 gives

```math
L\le(1+t)((1+2t)(1+t)+t)\le1+6t,
\qquad (\sqrt L+b^{-15})^2\le1+7t.
```

This bounds the open mass divided by $\mathcal D_{\mathrm{main}}$.
Section 7 bounds the non-open part in the same units by
$2t^2\le t$, since $2h/(q-1)\le3h b^{-10}\le t$ and $f\ge2$.
Thus $\nu\le8t$. Section 6 gives $1-(1-4t)^2/(1+8t)+b^{-10}\le17t$.

The [local Lean checks](../lean/LatticeFiltration/ProjectionBudget.lean)
`link_bound`, `mass_bound` and `error_bound` verify the last polynomial
bounds over the rationals. The middle check takes a nonnegative $l$
satisfying the bound on $l^2=L$, a nonnegative error at most $t/10$
and other mass at most $2t^2$. The last starts after clearing $1+8t$.

The outstanding formal task is to check the modified declarations in
the upstream Lean 4.35.0 and Mathlib project, including transport of
the sharper scaled Siegel inequality separately from the weaker
`IsAdmissible` field. The local rational model does not check these
changes or any analytic input to RH.
