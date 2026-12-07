# XCVI — Dominance order and partition equations

This classical reconstruction extracts Definition 16.1, Lemma 16.2
and the column-pair part of Definition 16.3 of Paper 1. The pinned
[Shape.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QLStatement/P01/Three/Shape.lean)
defines the order, reduced shapes and the paired shape;
[Dominance.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Shape/Dominance.lean)
proves the Abel identity and reduced-width estimate;
[Alpha.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Shape/Alpha.lean)
proves the paired column and quadratic loss formulas. The printed
PDF and browser-rendered math were not independently inspected in
this increment. No representation-theory, quantum or cryptographic
routine or new local Lean proof is claimed.

## 1. Ordered dominance and the discrete Abel identity

In fixed dimension $n$, put $S_g(x)=\sum_{i=1}^g x_i$ and $S_0=0$.
Following the source, $x\le_{\mathrm{dom}}y$ means all prefix sums of
$x$ are at most those of $y$ and the totals agree. The implementation
does not sort arbitrary vectors: ordinary majorization of unordered
lists requires first sorting them in decreasing order.

For a rational polygon $u_0=0,u_1,\ldots,u_n$, its linear evaluation is

```math
u(x)=\sum_{g=1}^n(x_g-x_{g+1})u_g
=\sum_{g=1}^n x_g(u_g-u_{g-1}),\qquad x_{n+1}=0.
```

Let $d_g=S_g(y)-S_g(x)$. Substituting
$y_g-x_g=d_g-d_{g-1}$ gives the exact difference

```math
u(y)-u(x)=
\sum_{g=1}^{n-1}d_g(2u_g-u_{g-1}-u_{g+1})
+d_n(u_n-u_{n-1}).
```

Under dominance the endpoint term vanishes. For a concave
polygon every curvature is nonnegative, so evaluation is monotone.
The result is strict if any positive prefix gap has positive curvature.
A linear polygon has zero interior curvatures and cannot distinguish
equal-size profiles. The certificate checks the full identity even
when either sufficient premise fails.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.partition_geometry import *
    >>> c = dominance_certificate((1,1,2),(2,1,1),(0,F(5,2),4,4))
    >>> tuple(map(int,c.gaps)), c.curvatures, c.difference, c.monotone
    ((0, 1, 1, 0), (Fraction(1, 1), Fraction(3, 2)), Fraction(5, 2), True)
    >>> dominance_certificate((1,1,2),(2,1,1),(0,1,4,9)).difference
    Fraction(-4, 1)

## 2. Symbolic partitions and reduced shapes

A shape consists of nonincreasing nonnegative integer rows
$\nu_1,\ldots,\nu_n$. Its compressed column multiplicities are
$a_g=\nu_g-\nu_{g+1}$, with $\nu_{n+1}=0$.
The row and column ledgers determine each other by cumulative
summation. Removing the full-height columns subtracts $\nu_n$
from every row and gives the reduced shape $\nu^\circ$.

Set $t_g=g(n-g)$ and $\tau=\lfloor n^2/4\rfloor$. The source's
functional is

```math
f(\nu)=\sum_{g=1}^n a_g t_g
=\sum_{i=1}^n(n+1-2i)\nu_i.
```

This is invariant under removal of full-height columns because
$t_n=0$. Its polygon has constant interior curvature two.
Therefore equal-size dominated shapes have
$f(y)-f(x)=2\sum_{g=1}^{n-1}d_g$. In particular strict
dominance gives a strict increase. Neither column evaluation
nor reduction enumerates the boxes of a diagram.

    >>> p = Partition((4,2,1,1))
    >>> p.multiplicities, p.reduced.rows, p.f
    ((2, 1, 0, 1), (3, 1, 0, 0), 10)
    >>> Partition.from_multiplicities(p.multiplicities) == p
    True

For Lemma 16.2(b), suppose $n\ge2$, $\nu$ reduced, and
$\mu$ dominated by $2\nu$. Then $f(\mu)\le2f(\nu)$.
If additionally the width of $\mu^\circ$ is at most that of $\nu$,
the loss is at least $f(\nu)/\tau$. Indeed the first and last
interior prefix gaps add to $2\nu_1-(\mu_1-\mu_n)$, at least
$\nu_1$. For $n=2$ these two gaps coincide; their double count
is still bounded by twice the sum of all interior gaps.
Since $f(\nu)\le\tau\nu_1$, the stated estimate follows.
The API rejects missing premises instead of treating a numerical
inequality as a certificate.

    >>> reduced_gap(Partition((2,0)),Partition((2,2)))
    (4, Fraction(2, 1))

## 3. Pair replacement and exact loss

For an interior grade $g$ and integer $m\ge0$, let $\alpha$
fit inside the rectangle of height $\min(g,n-g)$ and width $m$.
Write $\omega_g$ for one column of height $g$ and $c_j$ for
the positive column heights of $\alpha$. Starting from
$2m\omega_g$, replace one pair of height-$g$ columns for each
column of $\alpha$ by heights $g-c_j,g+c_j$. Height zero
contributes the zero shape. For $a=\alpha_1$ this gives

```math
\nu(\alpha)=2(m-a)\omega_g+
\sum_{j=1}^a(\omega_{g-c_j}+\omega_{g+c_j}).
```

The same rows are $(2m-\alpha_g,\ldots,2m-\alpha_1,
\alpha_1,\ldots,\alpha_{n-g})$ with trailing zero padding.
They are nonincreasing, have size $2mg$, and their first
$g$ rows sum to $2mg-|\alpha|$. The row formula recovers
$\alpha$ from the bottom block, so the construction is injective
for fixed $g,m$. Each pair replacement is dominated by the
original pair: at rank $h$ the number of occupied boxes is
$\min(h,g-c_j)+\min(h,g+c_j)\le2\min(h,g)$.
Finally $t_{g-c}+t_{g+c}=2t_g-2c^2$ gives the exact loss

```math
2m t_g-f(\nu(\alpha))=2\sum_j c_j^2
=2\sum_{c=1}^n a_c(\alpha)c^2.
```

Both implementations work on compressed multiplicities, even
for enormous widths. The full rectangle family $A_m$ contains
$\binom{m+\min(g,n-g)}{\min(g,n-g)}$ shapes (choose a multiset
of padded row values). Bounded enumeration can also select the
nonempty even-size subset; with $m=2j$ this is the source's $P_j$.

    >>> a = Partition((2,1,0,0))
    >>> b = paired_shape(a,2,3)
    >>> b.rows, b.size, paired_loss(a,2,3)
    ((5, 4, 2, 1), 12, 10)
    >>> b.dominated_by(Partition.rectangle(4,2,6))
    True
    >>> len(tuple(rectangle_partitions(4,2,3)))
    10

## 4. Determinant polygons and category support

For positive squared covolumes $V_g$ with $V_0=1$, the degree
polygon has heights $u_g=-\tfrac12\log V_g$. Its discrete
concavity is equivalent to $V_g^2\le V_{g-1}V_{g+1}$.
The weighted degree evaluation can be represented exactly by

```math
\exp(-2u(\nu))=\prod_{g=1}^n V_g^{a_g}.
```

The implementation returns the rational product, using a bit
budget, and checks polygon concavity by rational cross
multiplication. Under dominance the product inequality runs in
the opposite direction to the degree inequality because the
negative exponential is decreasing. This is compatible with
the degree polygon of [XLI](slope-canonical-polygon-translation.md);
supplying an arbitrary determinant list does not certify canonicality.

    >>> V = (1,1,2,8,64)
    >>> degree_polygon_concave(V)
    True
    >>> Partition((1,1,0,0)).determinant_product(V)
    Fraction(2, 1)
    >>> Partition((2,0,0,0)).determinant_product(V)
    Fraction(1, 1)

For small diagrams the category calculation freezes the complete
row-to-column rectangle, subtracts its absent slots and checks
contextual equality to the explicit occupied slots. Counting the
residual edges by source recovers the row profile, with distinct
column labels retaining all multiplicities. This is an incidence
certificate, not an assertion that partition addition is graph
union on unrenamed labels or that a graph proves the dominance
inequality.

    >>> incidence_equation(b)
    (5, 4, 2, 1)

Tests independently enumerate bounded column diagrams and rectangle
families, check the exact Abel identity and its negative controls,
the reduced-width bound, row/column pair formulas, injectivity,
log-free determinant products, contextual equality and huge-width
cases. Dimension, family size, incidence and determinant expansion
are budgeted. No dependencies change. These are standard
combinatorial identities specialized to the repository, not a
claim of novel representation theory.

Run with `python -m lattice_filtration_equations.partition_geometry`.

**Python example source:** [`partition_geometry.py`](../src/lattice_filtration_equations/partition_geometry.py)
