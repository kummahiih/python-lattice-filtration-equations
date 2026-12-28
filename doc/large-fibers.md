# How often does a reading leave a long list?

[CCXXIII](primitive-slopes.md) · [Earlier bounds](short-separators.md) ·
[Observation lattices](observation-lattices.md) ·
[Tied-roots paper, §§7–8](../paper/tied-roots/tied-roots.tex)

A list of size $m$ leaves $m(m-1)/2$ pairs unresolved. Counting only
the ambiguous inputs charges it $m$. We can control an intermediate
quantity, **the sum of the powers $m^{3/2}$**, using large changes of
the divisor error. We can also choose a tied row whose cost depends
on the actual diameter. Both estimates below are written proofs.

## 1. The tail of the list size

Fix a period $P\ge2$ and width $1\le w\le P$. A fiber consists of
all $x=Pk+r$ with $k\ge1$, $0\le r\lt w$ giving one reduced value
$E(x)/k=p/d$. Count nonsingleton fibers with minimum at most $X$.
Include **every** member, even above $X$. Write $m$ for the size
and $D$ for the diameter of each such fiber. Constants may depend on
$P,w$ and an arbitrarily small $\varepsilon\gt0$.

**Theorem.** For $T\ge2$ we have

```math
\#\lbrace m\ge T\rbrace \ll_\varepsilon X^{1/2+\varepsilon}T^{-3/2},
\qquad
\sum m^{3/2}\ll_\varepsilon X^{1/2+\varepsilon}.
```

Consequently the number of inputs in lists of size at least $T$ is
$O_\varepsilon(X^{1/2+\varepsilon}/\sqrt T)$. Lists of size at most
$T$ contribute $O_\varepsilon(X^{1/2+\varepsilon}\sqrt T)$ pairs.
For instance through size $X^{1/5}$ this gives exponent $3/5$ up to
an arbitrarily small loss. This improves the
[CCXXII bound](short-separators.md#how-many-bad-cutoffs-can-there-be)
in this range. A single exceptional list of size near the pointwise
diameter bound could still account for the full second moment.
Separately, using the [Li–Yang preprint, Theorem 1.2](https://arxiv.org/pdf/2308.14859#page=2)
in CCXXII gives full pair exponent $2\theta_\ast+\varepsilon$ with
$\theta_\ast=0.314483\ldots$. The tail proof needs only Huxley.

On a finite window the same moment bounds apply after truncation.
In the [indicator lattice](observation-lattices.md#reading-unresolved-pairs-from-the-canonical-filtration)
a fiber indicator has squared length $m$. Thus for the nonsingleton
fibers the second estimate controls the sum of the cubes of these
lengths. Each distinct length is weighted by its canonical rank jump.

### Two counts at one diameter

Group minima $y$ in $[Y,2Y)$ and diameters in $[H,2H)$ dyadically.
Take $131/416\lt\theta\lt1/3$. With $c=2\gamma-2$, [Huxley's
bound](https://doi.org/10.1112/S0024611503014485) on the divisor
error $\Delta(t)=\sum_{n\le t}\tau(n)-t(\log t+c+1)$ gives at
every member $z=Pl+s$

```math
E(z)=z(\log z+c)+\Delta(z),\qquad
\frac{p}{Pd}=\frac{E(z)}{z-s}=\log z+c+O(z^{\theta-1}).
```

This proves finiteness. Comparing with $y$ gives
$\log(z/y)=O(Y^{\theta-1})$, hence $D\ll Y^\theta$.
There is at most one hit per index, and all indices are multiples of
$d$. Therefore $P(m-1)d\le D+w-1$. For $m\ge T$ we have
$d\ll H/T$. The possible slopes lie in an interval of bounded length,
so there are $O(d)$ numerators per denominator. This gives
**$O(H^2/T^2)$ fibers**.

For the other count we can assume $H\ge Y^{1/4}$, since below that
scale the first count already suffices. Distinct minima in the group
are more than $3H$ apart for large $Y$. Otherwise their normalized
slopes differ by $O(Y^{\theta-1})$, while distinct rationals here
differ by at least $1/(Pdd')\gg Y^{-2\theta}$. This contradicts
$3\theta\lt1$.

Subtract the endpoint equations. The edge increment is
$D p/(Pd)+O(\log Y)$ because the remainders can differ. The derivative
of the smooth edge term is $\log y+c+1$ at the left endpoint. Thus

```math
\Delta(y+D)-\Delta(y)
=-D+O(\log Y+D Y^{\theta-1}+D^2/Y)\le-H/2.
```

Put $U=H/(100\log Y)$. Partition from the left into intervals of
length $U$ and one remainder shorter than $U$. On the remainder the
drop of $\Delta$ is at most $2U\log Y$, by monotonicity of the divisor
sum and the derivative of its main term. Since there are at most
$2H/U$ full intervals, one has a drop exceeding $V=U/10$. The chosen
left endpoints are separated by more than $H$, even after allowing
each point to move across its full interval of length $U$.

Apply [Ivić and Zhai, Theorem 1 (3.4) and Corollary 3.1](https://arxiv.org/pdf/1209.0872#page=4)
with exponent pair $(1/2,1/2)$ on each of $[Y,2Y]$ and $[2Y,4Y]$.
Here $V\ge U^{2/3}$ for large $Y$. The number of fibers is at most

```math
O_\varepsilon\left(Y^\varepsilon
(YU^2V^{-5}+Y^2U^6V^{-12})\right)
\ll_\varepsilon Y^{2+\varepsilon}/H^6,
```

using $H^3\ll Y$ and absorbing logarithms by starting with a smaller
exponent loss. This counts **one** large change per fiber, regardless
of the number of pairs it contains.

The two bounds cross at $H=(YT)^{1/4}$ apart from the exponent loss.
Sum the first geometrically below that point and the second above it.
Summing over $Y$ gives the asserted tail. Grouping by dyadic $T$ now
gives the moment, absorbing one logarithm. The two consequences use
$m\le m^{3/2}/\sqrt T$ above the threshold and
$m^2\le m^{3/2}\sqrt T$ below it.

**Conditional comparison.** [Jutila's increment conjecture](https://arxiv.org/pdf/1209.0872#page=4),
equation (2.5), would force $D\ll_\eta Y^{2\eta}$ for every small
$\eta\gt0$. Indeed for $D\ge y^\eta$ the endpoint drop is at least
$D/2$ for large $Y$, and at most $O_\eta(y^\eta\sqrt D)$ by the
conjecture since $D\ll Y^\theta$. The slope count and $m\le D+1$
would then give $O_\varepsilon(X^\varepsilon)$ pairs. Even this would
allow infinitely many collisions.

## 2. A tied row from the actual diameter

Let $x\ge1024$ and $0\le D\le5\lfloor\sqrt x\rfloor$ be integers.
There is an odd $j\ge5$ of size $O(D+x^{1/4})$ with **one positive
even quotient** $\lfloor z/j\rfloor$ throughout $[x,x+D]$. Here are
explicit choices. A tied row-3 fiber with minimum $x$ meets the
diameter hypothesis by [CCXXII §3](short-separators.md#3-short-second-rows).
The fixed count separates the fiber since $E$ strictly increases.

For odd $j$ let $f(j)=x/j$, and take differences with step two.
Write $g$ for the first difference and $a$ for the second.

```math
g(j)=\frac{-2x}{j(j+2)},\qquad
a(j)=\frac{8x}{j(j+2)(j+4)},\qquad
a(j)-a(j+2)=\frac{48x}{j(j+2)(j+4)(j+6)}.
```

We use the following elementary observation modulo two. If consecutive
increments have residues in $[b,B]$ with $0\lt b\le B\lt1$, add
these positive representatives. After $n$ steps with $nb\ge2$ the
lift crosses any specified residue, overshooting by at most $B$.

**Small diameter.** Put $J=\max(4D+1,20\lceil x^{1/4}\rceil)$.
If $J^3\le x$, use $j\le2J$. Indeed $J\ge20^4$. Between the first
odd indices at least $J$ and $3J/2$, the decrease in $a$ exceeds
$8x((J+6)^{-3}-(3J/2)^{-3})\gt2$. Take the first crossing down
through an even integer plus $1/16$. Each step loses at most
$48/20^4$. Since $68\cdot48/20^4\lt1/32$, the next 68 values,
including the crossing, have residues in $[1/32,1/16]$.

In the first 64 steps $g$ crosses $1/2$ modulo two. Starting there,
four consecutive values of $g$ have residues in $[1/2,3/4]$. Hence
$f$ crosses zero modulo two with residue at most $3/4$, still before
$2J$. Adding $D/j\lt1/4$ preserves the even floor. It is positive
since $2J\le x/2$.

**Other diameters.** If $J^3\gt x$, set
$K=\max(2D+2,8\lceil x^{1/3}\rceil)\le8J$.

- If $4K^2\le x$, then $K\ge2048$. Between the first odd indices
  at least $K$ and $3K/2$, the increase in $g$ exceeds
  $2x((K+4)^{-2}-(3K/2)^{-2})\gt2$. Each step is at most $1/64$.
  Cross $1/4$ modulo two. That value and the next seven have residues
  in $[1/4,3/8]$, so some $f$ reaches $[0,3/8]$ modulo two by
  $j\le2K$. Again $D/j\lt1/2$ and $2K\le x/2$.
- Otherwise take $L=\max(K,\lceil2\sqrt x\rceil)\le4K$.
  We have $2L\le x$ by the initial bounds on $D,x$. Put
  $h=\lfloor x/(2L)\rfloor$ and take the largest odd $j\le x/(2h)$.
  Then $L-1\le j\le2L$, since $h\ge x/(4L)$. Also
  $4h+D\le2x/L+D\le L-1$. Thus $2hj\le x\lt2hj+4h$
  keeps $x+D$ strictly below $(2h+1)j$.

The [Python construction](../src/lattice_filtration_equations/diameter_row.py)
bisects for the first crossing of the decreasing function $a$ or $-g$,
then tests at most 69 or 9 odd rows, respectively. The
[tests](../tests/test_diameter_row.py) check the endpoint inequalities
directly. The examples below use rounding, first differences and
second differences in turn. For the [four-point fiber](observation-decisions.md)
row 75 works if the tied counts may differ. Row 7 works if the two
roots may differ.

```pycon
>>> from lattice_filtration_equations.diameter_row import diameter_row
>>> for x, D in [(174097, 54), (385922344802, 802), (2**64+2, 1000)]:
...     j = diameter_row(x, D)
...     print(j, x//j, (x+D)//j)
837 208 208
58479 6599332 6599332
1320693 13967473193020 13967473193020

```

With only the minimum known, use the smaller of the square-root cap
and $3A+2$ when $6\lfloor x/6\rfloor\gt3A$, where $A$ is the
[explicit integer error bound](short-separators.md#2-a-smaller-search-before-measuring-any-edges-locally)
through $2x$. Otherwise keep the square-root cap. This works since
$x+D\le2x$. It gives an effective $O(x^{1/3}\log x)$ rule.

## 3. Mean measurement cost

For $0\le\lambda\le2$ the two counts in §1 give

```math
\sum mD^\lambda\ll_\varepsilon X^{1/2+\lambda/4+\varepsilon}.
```

Indeed at fixed $Y,H$ sum the tail over integer sizes starting at two,
counting the first term twice. The sum of sizes is $O(H^2)$ and,
for $H\ge Y^{1/4}$, also $O_\varepsilon(Y^{1+\varepsilon}/H^2)$
by splitting at $T=H^4/Y$ in the two bounds. Multiply by $(2H)^\lambda$
and sum on either side of $Y^{1/4}$, absorbing logarithms as before.

Ask row 3 and pay for a tied follow-up only on a nonsingleton global
inverse. Use §2 with the actual diameter and [CCXXI](cutoff-recovery.md)
below 1024. Sum $m(D^\lambda+x^{\lambda/4})$ using the displayed
estimate at $\lambda$ and at zero, with $x\le X$ the minimum.
With uniform input from 9 through $X$ and row price
$j^\lambda$, the mean cost is
$3^\lambda+O_\varepsilon(X^{-1/2+\lambda/4+\varepsilon})$.
For the row index itself the extra mean cost therefore decays with
exponent $1/4$ up to an arbitrarily small loss. The extra cost tends
to zero for every fixed $0\lt\lambda\lt2$. This excludes the work
of finding the complete inverse.
