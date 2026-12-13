# Research note for CL — Strictly stable finite-index sublattices

[Paper roadmap](arithmetic-flag-control-roadmap.md) · [CXLIX block theorem](block-flag-control.md)

This note closes the existence premise of the abstract block theorem.
The companion [CL certificate chapter](stability-certificates.md) implements exact rational witness construction and bounded complete stability decisions. It does not extend the current rank-one/two block solver or claim
priority for the classical stability or approximation arguments.
Here strictly stable means that every proper nonzero sublattice
has strictly larger normalized covolume than the full lattice.
Some literature uses "stable" for our non-strict semistability,
for example Shapira and Weiss, [Stable lattices and the diagonal
group](https://www.math.tau.ac.il/~barakw/papers/SW_JEMS.pdf)
(introductory definition located in the available text).

## 1. A strictly stable target in every dimension

In dimension n at least two use the root lattice A_n in the
sum-zero hyperplane of the standard integer lattice of dimension
n+1. In the basis e_i-e_(n+1) its Gram is T=I+J, where J is
the all-ones matrix. Its squared covolume is n+1.

Every rank-k sublattice has squared covolume at least k+1:
write its k independent generators as the columns of an integer
(n+1)-by-k matrix X whose rows sum to zero. Choose k independent
rows with a nonzero minor. Express the other rows in this row basis.
Their coordinates sum to minus one in each of the k positions.
For every basis-row position at least one outside row has a
nonzero coordinate there. Replacing that basis row with such an
outside row gives a nonzero minor. These k minors are distinct
from each other (each omits a different original row) and from
the original minor. By Cauchy–Binet the Gram determinant is a
sum of squares of integer minors, at least k+1. This bound is
attained by a coordinate A_k subsystem.

For every proper positive k, strict concavity of log(1+x)
between 0 and n gives

```math
(k+1)^n\gt(n+1)^k.
```

Thus A_n is strictly stable, with an explicit positive margin
simultaneously for all proper ranks. Dimension one is vacuous.
The proof does not require the sublattice to be primitive.

## 2. Rounding into an arbitrary Euclidean lattice

Let G be the positive definite real Gram of a rank-n lattice L.
Choose a real invertible C satisfying C^T G C=T. For example take
C=G^(-1/2) T^(1/2). Choose a positive rational epsilon less than
one satisfying, for all 1 <= k < n,

```math
\left(\frac{1+\epsilon}{1-\epsilon}\right)^{2kn}
\lt\frac{(k+1)^n}{(n+1)^k}.
```

Such an epsilon exists by Section 1; halving an initial rational
epsilon until the finitely many exact inequalities hold terminates.
Let t be any positive integer strictly larger than

```math
\frac{n\sqrt{\mathrm{tr}(G)}}{2\epsilon}.
```

Round each entry of tC to a nearest integer, obtaining H.
The Euclidean operator norm of the error matrix is at most its
Frobenius norm, which is at most n/2. For any coefficient vector x,
the G-norm of the error is therefore at most
(n/2) sqrt(tr(G)) times the ordinary Euclidean norm of x.
Since T is at least the identity as a quadratic form, the
relative error compared to t times the T-norm of x is below
epsilon. The triangle inequality in both directions gives the
quadratic-form bounds

```math
t^2(1-\epsilon)^2T\preceq H^TGH\preceq t^2(1+\epsilon)^2T.
```

The positive lower bound makes H invertible. It defines an
actual finite-index sublattice M=H Z^n in the original chart.
Fix $1 \le k \lt n$. Apply the lower bound to the Gram on any k independent integer
coefficient columns, then apply Section 1. Apply the upper
bound to the full Gram. Determinant monotonicity on positive
definite matrices gives

```math
\frac{\det G_{M'}^n}{\det G_M^k}
\ge \left(\frac{1-\epsilon}{1+\epsilon}\right)^{2kn}
\frac{(k+1)^n}{(n+1)^k}\gt1.
```

Here M' is any rank-k sublattice of M and G_M', G_M denote
their Grams in integral bases. For M' equal to M the ratio is one,
so the strict comparison applies only to proper positive ranks.
Thus M is strictly stable. The
construction also gives the explicit upper bound on its index

```math
[L:M]\le t^n(1+\epsilon)^n
\sqrt{\frac{n+1}{\det G}}.
```

The bound depends on the specified metric chart and is not
claimed to be sharp. Real rounding is a mathematical construction;
a robust exact rational implementation needs certified approximation
or an independently checked integer witness. Scaling M by positive
integers keeps strict stability and gives arbitrarily large admissible
indices (not necessarily every sufficiently large integer index).

## 3. Exact certificate without square roots

For rational G and supplied integral H, set F=H^TGH. Find a
positive rational c such that F-cT is positive semidefinite.
One can check this condition by all principal minors, or use a
strictly positive definite difference and Sylvester's criterion.
Check the following finitely many rational inequalities:

```math
c^{kn}(k+1)^n\gt(\det F)^k,\qquad 1\le k\lt n.
```

The form bound and the minor lemma prove strict stability for
all sublattices, without enumerating them. This is a sufficient
certificate, not a complete strict-stability test. The rounding
proof provides witnesses satisfying it, by taking a rational
c sufficiently close to the lower bound in Section 2 (for
rational epsilon and integer t that lower bound is rational).

Example in rank four: take the identity ambient Gram and
H=3I+J, where J is the four-by-four all-ones matrix. H has
eigenvalues 3,3,3,7 and index 189. Its Gram is 9I+10J,
so F-9T=J is positive semidefinite. The determinant of F
is 35721. The three strict rational inequalities hold for c=9.
The construction is not an index minimization method.

## 4. Consequence for the paper

For every projected block Q_i of any prescribed saturated
flag, Section 2 supplies a strictly stable finite-index
sublattice. Its positive integer multiples supply arbitrarily
large admissible block indices. Therefore every greedy step in
CXLIX exists, with no restriction on the quotient ranks.
The componentwise minimality proof and the HNF counting formula
now apply unconditionally to arbitrary prescribed saturated flags
in any positive rank. This is an existence and optimization
characterization, not an efficient higher-rank semistability solver.

The exact count S_i(q) in higher rank remains a separate problem.
The sufficient certificate above cannot be used to reject a block
that fails it. A complete finite decision procedure would need to
test all potentially destabilizing primitive sublattices, for example
using bounded integral exterior coordinates with decomposability
and saturation checks. The companion CL chapter implements that complete decision procedure separately from the sufficient certificate and the existing width-one/two optimized API.

The argument is derived from elementary root-lattice geometry,
Cauchy–Binet and rounding. Related literature includes the
classical stability definitions and sublattice approximation
constructions; [Dense Generic Well-Rounded Lattices](https://doi.org/10.1137/22M1532779)
has related A_n constructions, but well-roundedness differs from
strict stability. Only available bibliographic information and
excerpts were inspected. No priority claim or independent
verification of novelty is made. This note is a mathematical proof; the companion chapter documents the separate implementation and its proof scope. No publication is implied.
