# CCXXVI — Which coordinate views recover the canonical filtration?

[Observation lattices](observation-lattices.md) · [Integer scores](record-torsion.md) · [Polygon criterion](slope-polygon-criterion-translation.md) · [Observation scales](../neighbors.md#excess-entropy-and-observation-lattices)

[Published paper (v2)](https://certxiv.org/abs/certxiv:2612.00225v2) · [PDF](https://certxiv.org/pdf/certxiv:2612.00225v2.pdf) · [Lean proofs](https://github.com/kummahiih/coordinate-excess-entropy-lean/tree/f40660697751965c05fb87b21e1d7a5692984894) · [Verification and earlier edition](../paper/README.md#coordinate-excess-entropy-and-the-canonical-filtration-of-a-euclidean-lattice)

**Theorem.** Take any finite-index sublattice $M$ of $\mathbb Z^d$, $d\ge 1$, with the standard orthonormal coordinate frame. Write $D$ for its log index in bits and $P$ for its lower log-covolume polygon. If $F(r)$ is the greatest excess entropy of a fixed view of $r$ coordinates in the experiment below, its least concave majorant $\widehat F$ satisfies

```math
F(r)\le\widehat F(r)\le D-P(d-r).
```

The first comparison is for integer sizes. The second holds for every real $r$ in $[0,d]$. The two curves agree everywhere exactly when every proper canonical stage is a coordinate section. At a corner of $P$, contact already determines the unique best view.

The proof looks at what the observer **omits**. Those coordinates give the kernel of the projection on hidden classes. The same calculation works whether the checks are binary, ternary or of mixed orders.

## Which randomness lasts?

Choose a positive integer $m$ such that $m\mathbb Z^d\subseteq M$. In $G=(\mathbb Z/m\mathbb Z)^d$ draw one uniform coset of $B=M/m\mathbb Z^d$. At each tick sample uniformly and independently in that coset. Observe the same set $J$ each time.

A projected reading reveals its class modulo $\pi_J B$. The projected class is uniform because the map on cosets has equal fibers. Within any full class, projection also has equal fibers, so every lift of a projected class gives the same conditional law. The block entropy for $n\ge1$ therefore equals

```math
H_n^J=\log_2[\pi_JG:\pi_JB]+n\log_2|\pi_JB|.
```

The first term is $E_J$, the information shared by past and future. Drawing a new class independently at every tick would make it zero. Increasing $n$ and increasing $r=|J|$ answer different questions.

## Omit a set, take a section

Put $I=\lbrace1,\ldots,d\rbrace$, $S=I\setminus J$, $M_S=M\cap\mathbb Z^S$, with zeros outside $S$. Projection induces a surjection from $\mathbb Z^d/M$ to $\mathbb Z^J/\pi_JM$. A vector maps to zero precisely when subtracting an element of $M$ leaves a vector supported on $S$. The kernel is $\mathbb Z^S/M_S$. Reduction modulo $m$ preserves the projected index. Consequently

```math
[\mathbb Z^d:M]=[\mathbb Z^S:M_S][\mathbb Z^J:\pi_JM],
\qquad E_J=D-f(S),
\qquad f(S)=\log_2[\mathbb Z^S:M_S].
```

For $L\subseteq M$, let $w(L)$ be the base-two logarithm of its covolume in its real span. Set $w(0)=0$. A sublattice is saturated in $M$ if it contains every point of $M$ in that span. Each $M_S$ is saturated in $M$, has rank $|S|$, and satisfies $w(M_S)=f(S)$ since the coordinate cell has volume one.

Take the lower convex envelope $P$ of all saturated rank and weight points. For the convention using log squared covolume multiply the ordinates by two. With degree $-\ln\mathrm{covol}$ the upper polygon is $-(\ln 2)P$. Let $C$ be the lower polygon for just the coordinate sections and $a(k)$ their minimum weight in rank $k$. Restricting the choices can only raise the lower polygon. Reflecting both axes gives

```math
P\le C,\qquad F(r)=D-a(d-r),\qquad
\widehat F(r)=D-C(d-r).
```

## Why a corner selects one view

Rank minima exist because squared covolumes are positive integers by Cauchy–Binet. The vertices of $P$ specify the canonical stages. For saturated $U,V$ in $M$, let $T=U\cap V$ and $W$ be the saturation of $U+V$ in $M$. Then

```math
w(T)+w(W)\le w(U)+w(V).
```

Extend a basis of $T$ in both lattices. After projecting off the common span, combining the two lists costs at most the product of their volumes. Saturation can only decrease this volume. Ranks add exactly across the same inequality, so minimizers of $w(L)-\lambda \mathrm{rank}(L)$ are closed under these operations.

Choose $\lambda$ strictly between the slopes adjacent to a corner. All minimizers have the corner rank. Their intersection has that rank too, forcing equality by saturation. If $C$ touches $P$ there, the same price exposes the point on $C$. A finite plot realizes its exposed points. The resulting section is the unique canonical stage at this rank, and its span determines the omitted coordinates.

Conversely, a coordinate stage gives contact. Contact at all vertices gives equality throughout by convexity. On any maximal edge of $P$, the contact set is exactly the convex hull of the ranks at which sections attain that edge. Indeed, a convex combination can lie on the supporting line only if every term with positive weight lies there. Interpolation can hide a missing fixed-size view.

## What changes with the price?

Maximizing $E_J-\lambda |J|$ amounts to minimizing $f(S)-\lambda |S|$. Sections have intersection $M_{A\cap B}$ and saturated sum $M_{A\cup B}$, so $f$ is submodular. If $A,B$ minimize at $\lambda\lt\mu$, compete against their intersection at the first price and their union at the second. Adding gives

```math
0\le-(\mu-\lambda)|A\setminus B|.
```

Taking complements, every optimal view at the higher price is contained in every optimal view at the lower price. At one price the minimizers are closed under union and intersection. Let $A$ be their intersection and $B$ their union. The tied omitted sets are exactly $A\cup U$ with

```math
U\subseteq B\setminus A,\qquad
f(A\cup U)-f(A)=\lambda |U|.
```

On the optional coordinates, say that $x$ requires $y$ when every minimizing set containing $x$ also contains $y$. Intersect all minimizing sets containing $x$ to get its smallest required set. Unions of these smallest sets with $A$ give every possible tie. Group mutually required coordinates together and add groups in any order respecting their requirements. A fixed-size optimum strictly below the envelope never wins at any price.

Keep both extremal omitted sets at each tie, including a tie at price zero. At a price strictly exposing a vertex of $C$, the minimizing sets all have the same size, so closure under intersection makes the minimizer unique. At an edge price the two endpoint sets minimize, and nesting places every other minimizer between them. The distinct extremes therefore give exactly the vertex chain. A coordinate canonical stage uniquely minimizes at an exposing price for $P$, so it survives in this chain even if other stages are missing.

## A test for what the coordinate chain misses

Write $S_0,\ldots,S_t$ for the omitted sets at the successive vertices of $C$, from empty to full. Put $A_i=M_{S_i}$ and let $N_i=A_i/A_{i-1}$ with the orthogonal quotient metric. Its average weight per rank is the corresponding edge slope $\alpha_i$. For sublattices $V$ of the quotient, including zero, define

```math
\varepsilon_i=\max_{V\subseteq N_i}
\bigl(\alpha_i \mathrm{rank}(V)-w(V)\bigr).
```

Then

```math
\max_i\varepsilon_i\le\max_x(C(x)-P(x))\le\sum_i\varepsilon_i.
```

The maximum exists by the same integer Gram argument because the quotients are projections onto coordinate blocks. Saturation preserves rank and can only reduce volume. For the lower bound lift an attaining saturated $V$ to $A_i$. The lifted point lies exactly $\varepsilon_i$ below its coordinate edge. For the upper bound intersect any lattice $L$ with the $A_i$ in turn. Its successive images in $N_i$ have ranks $r_i$ summing to the rank of $L$. Projection away from the whole preceding span can only decrease volume compared with projection away from the preceding intersection. Saturating the images only helps. Thus

```math
w(L)\ge\sum_i\alpha_i r_i-\sum_i\varepsilon_i
\ge C(\mathrm{rank}(L))-\sum_i\varepsilon_i.
```

The last step fills the available ranks in increasing slope order. The right side is a convex minorant of the full plot, hence lies below $P$. This proves the bounds. In particular, the extremal price choices recover the canonical flag exactly when all these quotients are semistable, meaning $\varepsilon_i=0$ for every $i$.

Is the loss always the largest quotient defect? [Section 7.1 of v2](https://certxiv.org/pdf/certxiv:2612.00225v2.pdf#page=9) gives an orthogonal sum with two distinct edge slopes where both inequalities are strict. The defects contribute at a common price, and their peaks occur at different prices.

If $2\mathbb Z^d\subseteq M$, every individual sign flip preserves $M$. Uniqueness forces each canonical span to be invariant under all flips. Subtracting a flipped vector isolates a single component, so the span is coordinate. This explains why the binary case always gives equality of the envelopes.

## Can the information alone detect a missing stage?

Consider the kernels of $x+ay$ modulo five for $a=1,2$. Both project onto each axis and have index five. The calculation checks the index for the empty view, both singletons and the full view in that order.

```pycon
>>> def view_indices(a):
...     pairs = [((-a*y) % 5, y) for y in range(5)]
...     return tuple(5**len(J) // len({tuple(v[i] for i in J) for v in pairs})
...                  for J in ((), (0,), (1,), (0, 1)))
>>> view_indices(1), view_indices(2)
((1, 1, 1, 5), (1, 1, 1, 5))

```

For $a=1$, the vector $(1,-1)$ is shortest since no unit vector belongs. It gives a strict noncoordinate corner. For $a=2$, the vectors $(-2,1)$ and $(1,2)$ are orthogonal with squared lengths five and absolute determinant five. They form a basis, so $P=C$ is a chord. Both lattices have identical information for every view. Even in the second lattice $F(1)=0$ while $\widehat F(1)=\tfrac12\log_2 5$.

For a prime modulus $p$, the checks supported on $J$ form $B^\perp\cap\mathbb F_p^J$. Their dimension is $E_J/\log_2 p$. The first view size attaining $j$ check units is therefore the [generalized Hamming weight](https://doi.org/10.1109/18.133259) of the check code at dimension $j$. This uses the raw values. The [principal partition](https://doi.org/10.1016/0166-218X(80)90057-8) selects only supported sizes. Restricting the views to consecutive windows can break closure under unions, so its nesting question needs a separate argument.

## What is verified?

The [Lean replay](https://certxiv.org/objects/verifications/job-ab4bea3010ba/LTKMDFOC5G4KZO24QNNG2GR4T2/report.json) checks finite counts, ordered comparison and rigidity, nesting, ties and the defect bounds under explicit hypotheses. [Section 9](https://certxiv.org/pdf/certxiv:2612.00225v2.pdf#page=11) explains how the lattice supplies those hypotheses. The entropy limits, Euclidean volume arguments and examples are proved in the paper.

The bounds use the quotient lattices of a given $M$. [Chapter CCXXVII](forced-stages.md) adds one axis to the two examples above and proves that the readings force a common plane. It gives the [test in arbitrary dimension](structural-recovery.md#testing-one-stage) and shows why a forced stage may need [more than one price](forced-stages.md#how-many-prices-suffice).
