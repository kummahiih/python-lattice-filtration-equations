# When does the mean projection see the whole rank gain?

[Shared obstructions](shared-obstructions.md) ·
[Trace bound in §6](overlap-audit.md#6-a-finite-budget-for-random-subspaces)

[Frame separation](frame-separation.md#consequences-and-limits)
gives a positive lower bound for the pair correction in both
shortened arguments. Its size after many steps remains an issue.

Two distinct lines span a plane even when the angle between them is tiny.
A squared projection length can count them as almost coincident. The
discrepancy after **two** independent observations gives a guaranteed
correction after **any** larger number. There is also a correction for
drawing distinct indices that needs no angle data.

## Exact loss and equality

Take independent copies of a pair $(V,C)$ from a finite distribution
in a real or complex inner product space of dimension $D\gt0$. Write
$P$ for the orthogonal projector onto $V$ and assume $0\le C\le P$.
Let $Q_j$ project onto the orthogonal complement of the sum of the
first $j$ spaces and $D_j=\mathrm{tr}(Q_j)$. Put

```math
A=\mathbb E C,\qquad H=I-A,\qquad
G_j=\frac{\mathrm{tr}(H^j)-\mathbb E D_j}{D}.
```

**Theorem.** For integers $k\ge j\ge1$,

```math
G_k\ge G_j^{k/j}\ge0.
```

The constant is sharp, since $V$ equal to the whole space and $C=cI$
give $G_j=(1-c)^j$ for $0\le c\le1$. For any fixed $k\ge2$, equality
in the original bound $\mathbb E D_k\le\mathrm{tr}(H^k)$ holds exactly
when every positive-probability outcome uses $C=P$ and all those
projectors commute pairwise.

**Where the gap starts.** Put $H_P=I-\mathbb E P$ and
$M=\mathbb E(P-C)$. Then $DG_1=\mathrm{tr}(M)$. For an independent
copy $(V',P')$,

```math
DG_2=2\mathrm{tr}(H_P M)+\mathrm{tr}(M^2)
  +\mathbb E\left[\mathrm{tr}(PP')-\dim(V\cap V')\right].
```

Indeed $H=H_P+M$. Expand the square under the trace, use independence
to evaluate the product of means, and subtract
$D_2=D-\dim V-\dim V'+\dim(V\cap V')$ in expectation. The first
two terms are nonnegative by positivity. For the last term let $J$
project onto $V\cap V'$. Then

```math
\mathrm{tr}(PP')-\dim(V\cap V')
=\|PP'-J\|_{\mathrm{HS}}^2
\ge \tfrac12\|PP'-P'P\|_{\mathrm{HS}}^2.
```

The identity uses $PJ=P'J=J$. For the inequality the two off-diagonal
blocks of the commutator relative to $P$ have equal norm, and one
is a block of $PP'-J$. Thus the difference is zero precisely when
$P,P'$ commute, since then $PP'=J$. In the two-dimensional blocks
of [Halmos, Theorem 2](https://doi.org/10.1090/S0002-9947-1969-0251519-5)
the contributions to the two sides are $\cos^2\theta$ and
$\cos^2\theta\sin^2\theta$. Small positive angles rule out a reverse
inequality with a universal constant.

Consequently $G_2=0$ forces $M=0$, hence $C=P$ on the support, and
pairwise commutation. Conversely, in a common eigenbasis each axis
is missed independently **across draws** with probability given by
its entry in $H$. Summing gives equality for every $k$. It remains to
show that a positive gap persists.

## Propagating the gap

Order an eigenbasis of $H$ by $u_1\ge\cdots\ge u_D\ge0$.
Allow any diagonal weight $B$ with entries $b_1\ge\cdots\ge b_D\ge0$.
For the current missing projector $Q$ and its successor $Q'$ we have

```math
\mathbb E[\mathrm{tr}(Q'B)\mid Q]\le\mathrm{tr}(QHQB)
\le\mathrm{tr}(QHB).
```

Indeed $Q-Q'$ projects onto $QV$ for the next draw, so it dominates
$QCQ$. Independence gives the first inequality. By $Q^2=Q$ the
second difference is exactly

```math
\sum_{i\lt l}|Q_{il}|^2(u_i-u_l)(b_i-b_l).
```

Together with $\mathbb E[\mathrm{tr}((Q-Q'-QCQ)B)\mid Q]$ this
accounts for the entire loss in one step. The entries of $HB$ are
again decreasing and nonnegative. Starting at $Q_0=I$, iterate
with $B$ indicating each initial segment of the eigenbasis. Thus for
$x_i=\mathbb E(Q_j)_{ii}$,

```math
\sum_{i=1}^m x_i\le\sum_{i=1}^m u_i^j\qquad (1\le m\le D).
```

Do not infer the individual inequalities. For two equally probable
distinct nonorthogonal lines in the plane, $\mathbb E Q_2=H/2$ for
actual projectors, since only repeats miss anything. The smaller
eigenvalue $u$ of $H$ satisfies $0\lt u\lt1/2$, so $u/2\gt u^2$.

For $k\gt j$, distribute the total $\sum x_i$ from left to right,
filling capacities $u_i^j$ in order. Call the resulting entries $y_i$.
Each prefix sum of $y$ is the minimum of the total and the prefix
capacity, hence dominates the corresponding sum of $x$. Summation by
parts against $u_i^{k-j}$ and the last $k-j$ steps above give

```math
\mathbb E D_k\le\mathbb E\mathrm{tr}(Q_j H^{k-j})
=\sum_i x_i u_i^{k-j}\le\sum_i y_i u_i^{k-j}.
```

Write $z_i=u_i^j-y_i$. Then $0\le z_i\le u_i^j$ and
$\sum z_i=DG_j$. Subtracting and using convexity proves the theorem.

```math
DG_k\ge\sum_i z_i u_i^{k-j}\ge\sum_i z_i^{k/j}\ge D G_j^{k/j}.
```

To select deterministically with this correction, first minimize
$\mathrm{tr}(Q_j H^{k-j})$ over blocks of $j$ draws, then use the
[one-step rule](overlap-audit.md#6-a-finite-budget-for-random-subspaces).
For $j=2$ this requires a search over pairs at the first step.

There is a separate loss in keeping only the first two moments of $A$.
Write $T=\mathrm{tr}(A)\gt0$ and $q_0=\mathrm{tr}(A^2)/T$. The
second inequality in §6 replaces the weighted mean of
$F(a)=\sum_{l=0}^{k-1}(1-a)^l$ on the eigenvalues $a$ of $A$, with
weights $a/T$, by $F(q)$ for $q\ge q_0$ in $[0,1]$. At $k=2$ this
is exact for $q=q_0$ since $F$ is affine. For $k\ge3$ the function is
strictly convex and strictly decreasing. Equality then requires and
suffices that all positive eigenvalues equal $q$, independently of
whether the observations commute.

## Drawing distinct indices

Suppose the menu has $N$ equally likely indices. Different indices may
give the same subspace. Draw $1\le k\le N$ indices uniformly **without
replacement**. With $a_i=1-u_i$, $T=\mathrm{tr}(A)\gt0$,
$\mathrm{tr}(A^2)/T\le q\le1$ and $s_k=\sum_{j=0}^{k-1}N/(N-j)$,

```math
\mathbb E D_k\le\sum_i\prod_{j=0}^{k-1}
\left(1-\frac{Na_i}{N-j}\right)_+
\le D-\frac{T}{q}\left(1-(1-q)^{s_k}\right).
```

**Proof.** After $j$ choices every used $C$ satisfies $QCQ=0$.
Thus the conditional mean of the next compressed observation given
the history is $NQAQ/(N-j)$. Replace $H$ in the one-step inequality
by the positive part of $I-NA/(N-j)$, increasing the bound. Its
diagonal entries are decreasing in the same order, so backward
iteration gives the product. For commuting projectors this product
counts avoidance of the $Na_i$ indices covering each axis exactly.

For $b\ge1$ convexity gives $(1-ba)_+\le(1-a)^b$ on $[0,1]$.
Bound each product by $(1-a_i)^{s_k}$. For $s=1$ or $s\ge2$,
the continuous extension of

```math
\frac{1-(1-a)^s}{a}=s\int_0^1(1-ta)^{s-1}\;dt
```

is nonincreasing and convex. Jensen's inequality
with weights $a_i/T$ gives the claim. This improves the exponent
$k$ in §6 whenever $k\ge2$. The numerical bound is strictly better
if $q\lt1$. For $k=N$ one can use the stronger all-images estimate
$D_N\le D-T/q$ by Cauchy–Schwarz on the nonzero eigenvalues of $A$.

## What the translate estimates allow

[Rubinstein §13](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=46)
explains the moment calculation. The
[readable near-isometry and moment estimates](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L252-L303)
together with the restriction bound control the two inputs in
[§6](overlap-audit.md#applying-the-bound-to-translates).
For its capped map $L$ one also gets $DG_1=\mathrm{rank}(L)-T\le\varepsilon n$.
This upper bound gives no positive saving. The compact
[sum of dyads](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L298-L345)
ends in a preimage estimate. Its
[ramification step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean#L16-L40)
and [logarithmic selection](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L94-L115)
use existence of one good translate. That assertion alone supplies
no average intersection estimate.

For example, let a cyclic group of order eight act on $\mathbb C^2$.
Let its generator rotate by $90$ or $45$ degrees using the real
rotation matrix. Use the first coordinate inclusion, the entire source
and the identity target projector. Both examples have exact isometry,
$D=2$, $n=1$, $A=I/2$ and $`D\mathbb E_g\|L^*gL\|^2=1`$.
They give respectively the two axes and the four lines of §6. The
first saturates the independent bound for all $k$. The second has a
positive pair correction. Here is a check by direct ranks, with
one index per group element, so several indices can give the same line.

```pycon
>>> from itertools import product, permutations
>>> from sympy import Matrix, Rational, eye, zeros
>>> e, f = eye(2).col(0), eye(2).col(1)
>>> def projector(x):
...     return x*x.T / x.dot(x)
>>> def missed(samples):
...     values = [2 - Matrix.hstack(*xs).rank() for xs in samples]
...     return Rational(sum(values), len(values))
>>> for lines in ([e, f]*4, [e, f, e+f, e-f]*2):
...     ps = list(map(projector, lines))
...     H = eye(2) - sum(ps, zeros(2))/8
...     assert H == eye(2)/2
...     pair = sum((p*q).trace() - int(p == q) for p,q in product(ps, repeat=2))/64
...     gaps = [((H**k).trace() - missed(product(lines, repeat=k)))/2
...             for k in (2, 3)]
...     assert pair == 2*gaps[0] and gaps[1]**2 >= gaps[0]**3
...     print(pair, missed(permutations(lines, 2)))
0 3/7
1/4 1/7

```

The distinct-index estimate applies to §6 with $N$ the group order.
One may stop once $s_k$ reaches the former draw threshold or all
indices have been taken. If $k$ is small relative to $N$, the change
can be too small to save even one translate. A uniform positive
angle correction would require additional information, for example
an upper bound on the mean intersection dimension strictly below
$T^2/D$, since $\mathrm{tr}(A^2)\ge T^2/D$. Can the actual restricted
images supply one? These are written arguments and finite checks.
The [local Lean model](../lean/LatticeFiltration/ProjectionBudget.lean)
covers earlier rational comparisons in §6.
