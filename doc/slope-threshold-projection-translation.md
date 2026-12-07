# XXXIX. The threshold term via projection vanishing

Let $M=\mathbb Z^3$ have diagonal Gram $(1,1,4)$ and take $t=0$.
The maximum values of $\deg W-t \mathrm{rk} W$ in ranks
zero through three are $(0,0,0,-2)$ in units of $\tfrac12\ln 2$.
The line $B=\mathbb Z e_1$ is a maximizer, but the quotient by it
still has the unit vector $e_2$, hence maximum slope $0$. The plane
$F=\mathbb Z e_1+\mathbb Z e_2$ is the greatest maximizer, and
$M/F$ has slope $-2$ in the same units. Only the plane passes the
strict quotient condition of Theorem 10.7(a).

```py
>>> from lattice_filtration_equations.slope_threshold_projection import (
...     orthogonal_cut, projection_witness,
... )
>>> e = (0, 0, 2)
>>> result = orthogonal_cut(e, 0)
>>> result.rank_best
(0, 0, 0, -2)
>>> result.coordinate_maximizers, result.largest
(((), (0,), (1,), (0, 1)), (0, 1))

```

Here and in the checker, the diagonal entries are $2^{e_i}$.
Cauchy–Binet bounds the squared covolume of any rank-$k$
sublattice below by the product of the $k$ smallest entries:
at least one squared integral minor of a basis is at least one.
The smallest-coordinate span attains that product. For an
orthogonal coordinate sublattice its maximum slope, in the chosen
units, is the largest of the $-e_i$ in its support: the rank-wise
upper bounds are averages of those slopes, and a line realizes the
largest one. Duality gives the minimum slope as the smallest.
Neither calculation assumes the theorem being checked.
The coordinate enumeration is not a general sublattice search.

## Theorem 10.7(a,b), following the paper

For any lattice $M$ over $\mathcal O$ and real $t$, there is a
unique saturated $F$ with $\mu_{\min}(F)\ge t$ and
$\mu_{\max}(M/F)\lt t$. It contains every sublattice satisfying the
first inequality, is contained in every saturated cut satisfying
the second, and is the greatest maximizer of the score
$H_t(W)=\deg W-t \mathrm{rk} W$. Use the empty-lattice values
$\mu_{\min}(0)=+\infty$ and $\mu_{\max}(0)=-\infty$; this
includes $F=0$, $F=M$, and $M=0$.
See the [pinned source, printed pp. 56–57](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf).

1. **Existence and saturation of a score maximizer.** By Index a
   nonsaturated sublattice strictly increases its degree, without
   changing rank, upon saturation. So it suffices to maximize
   among saturated submodules. Since $H_t(0)=0$, only scores at
   least zero need be considered. If $r=\mathrm{rk} M$, their
   degrees are at least $-|t|r$. Finiteness of bounded-degree
   saturated submodules (Lemma 10.5) gives a finite nonempty
   list above this bound and hence an attained maximum.
2. **Every maximizer has large minimum slope.** Let $Y$ maximize
   $H_t$ and let $W$ be any proper saturated submodule of $Y$.
   Rank and degree additivity give the identity

$$
H_t(Y)-H_t(W)=\mathrm{rk}(Y/W)(\mu(Y/W)-t).
$$

   Since its left side is nonnegative, every nonzero quotient
   used in defining $\mu_{\min}(Y)$ has slope at least $t$.
   If $Y=0$ the condition is vacuous.
3. **Choose maximal rank for a strict quotient condition.** Pick
   a maximizer $F$ of largest rank. A nonzero saturated submodule
   of $M/F$ is $U/F$ for a saturated preimage $U$, and $U$
   has strictly larger rank. The rank inequality rules out a
   tie in score, so $H_t(U)\lt H_t(F)$. The same identity with
   $U,F$ gives $\mu(U/F)\lt t$. When $M/F$ is nonzero its
   maximum slope is attained, so this is a strict upper bound
   on that maximum, not merely a bound on a possibly
   unattained supremum. When $M/F=0$ use the empty convention.
4. **One vanishing statement gives both inclusions.** For any
   sublattice $Y\subseteq M$ with $\mu_{\min}(Y)\ge t$ and
   any saturated $B$ with $\mu_{\max}(M/B)\lt t$, the composite
   $Y\hookrightarrow M\to M/B$ has norm at most one at each
   place by restriction and orthogonal projection. Lemma 10.6
   with $c=0$ makes it zero, so its image in the quotient is
   trivial and $Y\subseteq B$. Putting $B=F$ or $Y=F$
   gives the two inclusions in (b); applying both to another
   candidate satisfying (a) proves uniqueness. Step 2 and
   the first inclusion give greatestness among all maximizers.

The proof does not deduce containment from a score inequality
alone. It uses that inequality to obtain the slope premises for
a projection, then proves the projection is zero and identifies
its kernel. A maximal-rank maximizer is not called the greatest
until the containments have been proved.

## The projection equation and its negative control

The compact frozen category equation is

```
O * ((C("Y") * (C("M") + I)) * C("M/B")) * O
```

It generates both sides of the factorization and its shortcut.
The executable checks contextual equality against the expanded
three-arrow graph and, independently, compares the composite
matrix with the matrix obtained by restricting the quotient
map directly to the chosen domain. The contraction is checked
by comparing the pullback Gram to the domain Gram.
The zero and nonzero controls have **the same graph**:

```py
>>> good = projection_witness(e, 0, (1,), result.largest)
>>> bad = projection_witness(e, 0, (1,), (0,))
>>> good.edges == bad.edges
True
>>> tuple(tuple(map(int, row)) for row in good.matrix)
((0,),)
>>> tuple(tuple(map(int, row)) for row in bad.matrix)
((1,), (0,))
>>> [(w.source_passes, w.contraction, w.quotient_passes, w.vanishes)
...  for w in (good, bad)]
[(True, True, True, True), (True, True, False, False)]

```

In the negative control the rank-one maximizer leaves a unit
direction in the quotient; replacing the strict cutoff by a weak
one would wrongly predict its projection vanishes. The zero matrix
in the positive control has a typed domain and codomain and retains
its graph edge. Neither the empty graph nor a cancellation of
labels is the zero-map proof. The category equation is useful for
routing the composite and keeping all boundary labels; direct
matrix computation is simpler for this one coordinate example.
The graph cannot supply metric hypotheses, score finiteness or
the module-theoretic kernel interpretation.

## How upstream Lean organizes the argument

- In [generic slope scale](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Slope/Scale.lean#L21-L81),
  `IsMaxH.le_muMinOn` and `exists_isMaxH_rk` implement the score
  and maximal-rank steps. [Generic slope basics](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Slope/Basic.lean#L64-L75)
  derives the finite upper level sets and obtains a maximum
  using a cofinite-filter argument.
- Generic `existsUnique_ge` uses `le_of_slopes` in both directions.
  [The body](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Slope/Basic.lean#L170-L186)
  is the order-level version of vanishing for the canonical
  projection: it compares the slope above the meet to the slope
  below the join by rank modularity and degree supermodularity.
  This is not a direct use of the paper's general map lemma and
  not the alternative score-maximizer proof from XXX.
- The [Hermitian wrappers](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Filtration/Scale.lean#L89-L132)
  use the generic proof for uniqueness and the second containment.
  The first containment, for a possibly nonsaturated sublattice,
  really applies `eq_zero_of_slopes` with the quotient projection
  and unit norm bound, then uses its kernel. The score wrappers
  account for nonsaturated sublattices by Index.

Local Lean checks the signed score difference and the strictness
forced by a maximal-rank tie rule in an integer abstraction. The
metric projection, existence of slopes, and geometric
characterization remain written arguments or upstream theorems.

Run `python -m lattice_filtration_equations.slope_threshold_projection`.

**Python example source:** [`slope_threshold_projection.py`](../src/lattice_filtration_equations/slope_threshold_projection.py)
