# XXXVII. Recovering a stage from a finite candidate polygon

Consider the orthogonal Gram diagonal $(1,16,64)$. In units of
$\tfrac12\ln 2$, the canonical polygon has values $(0,0,-4,-10)$:
the coordinate rank minima follow from Cauchy–Binet as in
[XXXVI](slope-polygon-criterion-translation.md). Keep only the zero
lattice, the first coordinate line and the full lattice. Their
polygon is $(0,0,-5,-10)$, with maximum error $1$. The slope drop
at rank one is $4$, so rank one must be represented by its
canonical line. At rank two the drop is $2$, exactly twice the
error, and the canonical plane is absent.

```py
>>> from lattice_filtration_equations.slope_candidate_polygon import (
...     candidate_polygon, recover_large_gap,
... )
>>> candidates = ((0, 0), (1, 0), (3, -10))
>>> q = candidate_polygon(3, candidates)
>>> tuple(map(str, q.values))
('0', '0', '-5', '-10')
>>> q.witnesses
((0, (0,)), (1, (1,)), (3, (2,)))
>>> recover_large_gap((0, 0, -4, -10), candidates, 1)
((1, 1),)

```

This example makes the strict factor of two sharp even when the
candidate set already consists only of canonical terms. The checker
takes the true polygon as input; it does not construct it or find
missing submodules.

## Definition 10.12: the smaller polygon

In the [pinned paper, printed p. 60](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf),
let $\mathcal W$ be a finite family of saturated submodules of $M$
containing $0,M$. Its polygon $q=p_{\mathcal W}$ is the least
concave majorant, on integer ranks, of their rank-degree points.
It is the upper boundary of the convex hull of those points.
The endpoint ranks determine the endpoint heights because
saturation leaves only one submodule at each endpoint rank.
The true polygon $p=p_M$ bounds all the candidate points, so
$q\le p$ by minimality.

If the candidates form a chain of canonical terms, each point is
on $p$. Interpolating linearly between consecutive selected points
gives a concave function because slopes of secants on consecutive
intervals of a concave function do not increase. It majorizes the
candidate points, so $q$ is no higher. Conversely concavity forces
$q$ at least as high as each interpolating chord since it dominates
its endpoints. Thus interpolation is exact. Without the chain of
canonical terms the same assertion about all consecutive candidate
points can fail: some candidates may lie below the envelope.

## Lemma 10.13: from a sharp corner to the actual term

Assume a global vertical bound $p\le q+\eta$ with $\eta\ge0$. For a
proper canonical stage $Y$ of rank $g$, the successive-slope drop
is $\mu_g-\mu_{g+1}=2p(g)-p(g-1)-p(g+1)$. Suppose it is strictly
larger than $2\eta$. Then

$$
2q(g)\ge2p(g)-2\eta\gt p(g-1)+p(g+1)\ge q(g-1)+q(g+1).
$$

The last inequality gives a strict vertex of the candidate envelope.
A candidate $X$ must attain it. Otherwise there is a strictly
smaller height $b\lt q(g)$ still dominating all candidate degrees at
rank $g$: use their finite maximum, or any smaller number if that
rank is absent. Replace $q(g)$ by the greater of $b$ and
$(q(g-1)+q(g+1))/2$. Both are strictly smaller than $q(g)$. This
preserves the concavity inequality centered at $g$ by the choice of
the midpoint. At a neighboring center the lowered value appears
only on the right, so the inequality becomes weaker; all other
centers are unchanged. The updated function still dominates every
candidate, contradicting leastness.

Now $2\deg X=2q(g)\gt p(g-1)+p(g+1)$, the stronger inequality in
the display. Use Lemma 10.11 with the **true** polygon $p$ as its
concave upper bound to conclude $X$ is a proper term. The candidate
polygon $q$ cannot generally serve as that upper bound: it need
not dominate the full rank profile. Since canonical terms are
nested and $X,Y$ have the same rank, they are the same saturated
submodule. This last step is about submodules, not equality of
rank-degree labels.

## Exact finite computation and graph scope

At each occupied rank, retain its highest degree for computing
the hull, while retaining the identities of all original input rows.
Read ranks in increasing order and remove a middle point whenever
its incoming slope is no larger than its outgoing slope, including
equality. The longer chord lies above the two former chords, so this
maintains majorization of all processed points after each removal.
After the final rank the chords have decreasing slopes; they
give a concave majorant. Every surviving vertex is an input point.
Any concave majorant must lie above the chord between each pair
of survivors and hence above the computed envelope. Exact rational
comparisons suffice in supplied degree units.

The graph works with a frozen rectangle `R(V,A)` from surviving
vertex slots to original candidate labels. For each vertex $v$,
subtract its row rectangle to all candidates not attaining its
rank and degree. The residual is the incidence to the attaining
candidates, checked against a separately built union of attaining
rows. This makes duplicate-coordinate inputs explicit:

```py
>>> q = candidate_polygon(3, ((0, 0), (1, 2), (1, 2), (1, 1), (2, 1), (3, 0)))
>>> q.witnesses
((0, (0,)), (1, (1, 2)), (3, (5,)))

```

A collinear point at rank two is not a strict vertex; submaximal
points at a vertex rank are not witnesses. Two input rows with
identical points are not identified by the graph. The mathematical
proof establishes uniqueness of an actual saturated submodule
only after the strict criterion, not for arbitrary point lists.
Direct grouping is a simpler way to implement this incidence.
The category equation organizes witness bookkeeping; it does not
prove concavity, verify geometry, or claim a speed improvement.

## Original and local Lean

The upstream
[`HermitianLattice.isLeast_polygonOf` and `determined`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Lemmas/Degrees.lean#L351-L390)
delegate to the generic
[`Degree` finite polygon results](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Slope/PolygonOf.lean#L30-L89).
The upstream [`IsPlot.mem_of_isVertex`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Analysis/Polygon/Majorant.lean#L72-L107)
chooses a lower test height by the same midpoint-or-upper-bound
argument, in a more general setting requiring finiteness only above
a fixed height. Upstream then applies the proper-term criterion and
equal-rank uniqueness. Local Lean checks the strict comparison under
vertical error and the existence of the lowered height in doubled
integer units. It is not a formalization of the full polygon,
the hull routine, or stage recovery.

Run `python -m lattice_filtration_equations.slope_candidate_polygon`.

**Python example source:** [`slope_candidate_polygon.py`](../src/lattice_filtration_equations/slope_candidate_polygon.py)
