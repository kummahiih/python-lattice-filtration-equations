# How much of the target can the translates miss?

[Overlapping observations](overlap-information.md) ·
[Weighted incidence](overlap-incidence.md) ·
[Source notes](../neighbors.md#information-from-overlaps)

Two checks of [PR #383](https://github.com/kummahiih/python-lattice-filtration-equations/pull/383)
lead to stronger bounds under the same mathematical inputs. The first
keeps the two errors separate while selecting translates. The second
counts only nonzero kernel vectors. Both arguments below are on paper.
The source links pin the shortened Alpöge–Claude development at
`72fead1`. We inspected the statements and proof steps without
rebuilding that project. These calculations supply no analytic estimate
for RH.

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

**Next check.** Can the actual translates rule out a nearly invariant
image like the scaled inclusion? To improve the leading constant one
needs information beyond the two Hilbert–Schmidt estimates. For the
minor bound, can the two sums of square roots be estimated directly
for the frame vectors in the arithmetic application?
