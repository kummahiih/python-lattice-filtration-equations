# XXXVI. A strict local certificate for a canonical stage

In the orthogonal lattice with Gram diagonal $(1,1,4,4)$, the span of
the two unit coordinate vectors is canonical. A rank-two plane formed
by taking one coordinate from each pair is not. This is not a rank
test: the two planes have squared covolumes $1$ and $4$, while the
neighboring ranks have minima $1$ and $4$. Only the first plane
passes the strict comparison $v(W)^2\lt 1\cdot4$. This chapter explains
why the comparison certifies the actual sublattice, not just its rank.

```py
>>> from lattice_filtration_equations.slope_polygon_criterion import (
...     a2_pair_controls, certify_candidates, failed_concavity,
...     orthogonal_rank_minima, strict_local,
... )
>>> v = orthogonal_rank_minima((1, 1, 4, 4))
>>> v
(1, 1, 1, 4, 16)
>>> certify_candidates(v, v, ((2, 1), (2, 4), (1, 1), (3, 4)))
(0,)

```

By Cauchy–Binet each squared covolume in rank $g$ is a sum of
products of $g$ diagonal entries weighted by squares of integer
minors. At least one minor is nonzero. The product of the $g$ smallest
entries therefore gives a lower bound, attained by their coordinate
span. This supplies the global minima independently of the checker.

## What the paper proves

[Lemma 10.11, printed p. 60](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
uses a saturated submodule $W$ of proper nonzero rank $g$ in $M$.
Write $d_M(j)$ for the maximum degree at rank $j$. If a concave
degree bound $u$ dominates $d_M$ at every rank and

$$
2\deg W\gt u(g-1)+u(g+1),
$$

then $W$ itself is a proper term of the canonical filtration. No
assumption that $W$ attains the maximum at rank $g$ is required.

1. By Definition 10.9 the polygon $p=p_M$ is the least concave
   majorant of $d_M$. A discretely concave bound on integer ranks
   has a concave linear interpolant, so $p\le u$ at the ranks.
   Thus $2p(g)\ge2\deg W\gt u(g-1)+u(g+1)\ge p(g-1)+p(g+1)$.
   This is a genuine corner rather than an intermediate point
   on a straight segment. Corollary 10.8 (Characterization)
   gives the canonical term $X$ there, with $\deg X=p(g)$.
2. Suppose $W\ne X$. Saturated submodules of equal rank cannot
   be in proper containment: after extending scalars they would
   have the same span and saturation recovers each from its span.
   Put $J=W\cap X$ and $K=\mathrm{sat}_M(W+X)$. If $J$ has rank
   $g-c$, then $c\ge1$ and $K$ has rank $g+c$ by the dimension
   formula over the fraction field. Both ranks are in range.
3. By the [parallelogram rule](slope-source-audit.md), followed by
   the polygon bounds and concavity,

$$
2\deg W\le\deg W+\deg X
\le\deg J+\deg K
\le p(g-c)+p(g+c)
\le p(g-1)+p(g+1).
$$

   For the last step let $s(j)=p(j)-p(j-1)$. For $1\le k\lt c$,
   the increase on shrinking the symmetric spread from $k+1$
   to $k$ is $s(g-k)-s(g+k+1)\ge0$. This also covers $c=1$,
   when the outer and inner sums coincide. The final bound
   contradicts the strict inequality in step 1. Hence $W=X$.

The proof follows the source order: first locate a corner, then rule
out a distinct submodule with the same rank. Replacing the second
step by “rank determines the term” would be circular: it determines
a term only after we know the candidate is one.

## What the category equation computes

Freeze a finite input list and use disjoint labels for candidates
and for integer slots of the supplied cap. Write $R(A,B)$ for
the frozen rectangle `O * (C(*A) * C(*B)) * O` when both sides
are nonempty. Let $A_g$ be the candidate labels of rank $g$,
$A$ all candidate labels, $B$ all cap slots, and $B_g$ the
two slots $g-1,g+1$. The actual graph calculation is

$$
R(A,B)-\sum_{g:A_g\ne\varnothing}R(A_g,B\setminus B_g)
=\sum_{g:A_g\ne\varnothing}R(A_g,B_g).
$$

The checker compares the residual contextually to a direct per-row
construction, then reads each row's two cap values from the residual.
For an empty candidate list it returns no certificates. Grouping by
rank lets the same subtraction describe every candidate of that rank;
direct array indexing is simpler for this example and the graph is
not evidence of a speedup.

Only the routing identity is graph equality. Rank and saturation
are geometric input, as are the true all-ranks minima. The
parallelogram inequality has its own typed/metric proof (XXXI).
Domination, concavity and strictness are ordered comparisons, not
labels that assert geometry. In the runnable Euclidean slice we
write degree as $-\tfrac12\ln v$. Concavity of $u$ becomes
$b_j^2\le b_{j-1}b_{j+1}$ for its positive encoding $b_j$;
majorization becomes $b_j\le v_j$ for the true rank minima
$v_j$. The certificate is $v(W)^2\lt b_{g-1}b_{g+1}$, checked
exactly without taking logs. Failure of the test does not disprove
canonicity, since a loose upper bound can hide a corner.

## Each hypothesis does work

- **Strictness.** In the standard lattice $\mathbb Z^2$ the flat cap
  matches the polygon. Every primitive unit coordinate line meets the
  comparison with equality, but there is no proper canonical term.
- **Majorization.** For the same flat lattice, a constant negative
  degree cap is concave. The strict comparison now passes even though
  that cap is below the rank profile and there is no proper term.
- **Concavity.** Take two orthogonal copies of the rank-two Gram
  matrix $`\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$. The exact squared
  covolume minima by rank are $(1,2,3,6,9)$. Rank one has minimum
  squared norm $2$: the Gram form is even and positive, and a
  coordinate attains it. Rank two has minimum $3$: an exact exterior
  scan finds the two coordinate block planes and no others at height
  at most $3$. Independently, a Gauss-reduced basis of any rank-two
  sublattice has squared lengths $b\ge a\ge2$ and inner product
  of magnitude at most $a/2$, so its determinant is at least
  $a(b-a/4)\ge3$. At rank three, primitive hyperplanes correspond
  to primitive covectors, with squared covolume equal to the full Gram
  determinant times the squared dual norm. This follows by extending
  a basis of the kernel of the covector with an integral vector
  evaluated to $1$, or by the dual metric formula. The two dual
  blocks have shortest squared norm $2/3$, since their norms are
  $2/3$ times the positive integer form $x^2-xy+y^2$ in each block.
  Rank four has determinant $9$. The degree profile itself majorizes
  $d_M$ trivially, but is not concave. The raw comparison wrongly
  suggests a rank-two stage because $3^2\lt 2\cdot6$. In fact, the
  endpoint chord majorizes all five degrees: its squared encoding is
  $3^{j/2}$ at rank $j$, no larger than each minimum. Any concave
  majorant must lie above the endpoint chord in degree units, so
  the polygon is that chord and has no proper term.

```py
>>> from fractions import Fraction
>>> minima, planes = a2_pair_controls()
>>> tuple(map(int, minima))  # values are exactly integral
(1, 2, 3, 6, 9)
>>> planes
((0, 0, 0, 0, 0, 1), (1, 0, 0, 0, 0, 0))
>>> strict_local(minima[2], minima[1], minima[3])
True
>>> failed_concavity(minima)
(1, 3)
>>> certify_candidates((1, 1, 1), (1, 1, 1), ((1, 1),))
()
>>> certify_candidates((1, 1, 4), (Fraction(1, 4), Fraction(1, 2), 4), ((1, 1),))
()

```

The last example has a real corner but an upper bound too loose for
the strict comparison. This distinguishes a sufficient certificate
from an if-and-only-if test.

## Original and local Lean

The upstream wrapper
[`HermitianLattice.criterion`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Lemmas/Degrees.lean#L343-L348)
applies
[`Degree.isTerm_of_concave`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Slope/Polygon.lean#L249-L270).
The generic theorem follows the same steps using `polygon_le`,
`exists_isTerm_of_isVertex`, rank modularity, degree
supermodularity and `ConcaveUpTo.outer_le_inner`. The two
local Lean lemmas verify only the integer arithmetic that produces
the strict corner and combines the supplied inequalities to exclude
a competitor. They do not prove existence of a canonical term or
build a polygon or a Hermitian lattice.

Run `python -m lattice_filtration_equations.slope_polygon_criterion`
for both exact examples. See the [proof index](source-proof-index.md)
for dependency status.

**Python example source:** [`slope_polygon_criterion.py`](../src/lattice_filtration_equations/slope_polygon_criterion.py)
