# CXXVIII — Distance concentration along canonical slope stages

## 1. Orthogonal canonical quotients

In the orthogonal rational Gram chart of [CXXIII](cell-concentration.md),
the existing canonical filtration groups all coordinate axes of equal
squared length and orders the groups by strictly increasing squared
length. This follows from the integer orthogonal solver and uniform
denominator clearing in the rational filtration API. It is not a
new canonical filtration algorithm.

Write $a_j$ for the common squared axis length of a quotient stage,
$m_j$ for its rank, and $I_j$ for its set of original coordinate
indices. Its squared quotient covolume is $a_j^{m_j}$, and its
slope is $(\log a_j)/2$. The indices form a partition of the
original axes. Tied slopes form a single stage.

Let the independent coordinates $U_i$ be uniform on the interval
from $-1/2$ to $1/2$ as in [CXXIV](distance-moments.md).
Define the contribution of the stage to squared nearest-point
distance by

```math
D_j=a_j\sum_{i\in I_j}U_i^2.
```

Each group uses disjoint independent coordinates. Therefore the
stage contributions are independent and

```math
D=\sum_jD_j,\quad
\mu_j=\mathbb E[D_j]=\frac{m_j a_j}{12},\quad
\sigma_j^2=\mathrm{Var}(D_j)=\frac{m_j a_j^2}{180}.
```

Both means and variances add. This is a result about continuous
uniform volume on the centered orthogonal Voronoi cell; it is
not an assertion of independence for an arbitrary lattice flag.

## 2. Original axis labels and exact shares

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.filtration_concentration import orthogonal_filtration_moments
>>> g = (4, 1, 16, 4)
>>> l = Lattice("orthogonal", tuple(tuple(x if i == j else 0 for j in range(len(g))) for i, x in enumerate(g)))
>>> p = orthogonal_filtration_moments(l)
>>> tuple(s.axes for s in p.stages)
((1,), (0, 3), (2,))
>>> tuple(s.rank for s in p.stages)
(1, 2, 1)
>>> tuple(s.mean_share for s in p.stages)
(Fraction(1, 25), Fraction(8, 25), Fraction(16, 25))
>>> tuple(s.variance_share for s in p.stages)
(Fraction(1, 289), Fraction(32, 289), Fraction(256, 289))

```

Indices are zero-based in the original coefficient chart. The
quotient ranks are not the cumulative ranks of the flag.
The largest squared-length group in this example contributes
64 percent of the mean and more than 88 percent of the variance.
The API returns the actual rational canonical stages, which
can also be passed to the existing category-equation encoding
of the filtration. The moment ledger is not itself a claim of
contextual equality or a new graph rewrite.

## 3. Effective concentration rank

For the squared-length weights $g_i$ define the dimensionless
effective rank for this distance statistic by

```math
n_{\mathrm{eff}}=\frac{(\sum_i g_i)^2}{\sum_i g_i^2}
=\frac{(\sum_j m_j a_j)^2}{\sum_j m_j a_j^2}.
```

It is at least one by positivity and at most $n$ by
Cauchy–Schwarz. For positive rank greater than one the lower
inequality is strict. The upper equality holds exactly when
all squared lengths coincide. The expression is not an
algebraic rank of a matrix or a canonical polygon invariant
for general nonorthogonal charts.

The relative variance is exactly

```math
\frac{\mathrm{Var}(D)}{\mathbb E[D]^2}
=\frac{4}{5n_{\mathrm{eff}}}.
```

Thus a fixed relative half-width $b\gt0$ around the mean
has outside probability at most

```math
\min\left(1,\frac{4}{5n_{\mathrm{eff}}b^2}\right)
```

by the CXXIV Chebyshev bound (which also includes a support
check). The effective rank quantifies anisotropy for this
particular statistic, not all forms of lattice concentration.

```pycon
>>> p.effective_rank, p.relative_variance
(Fraction(625, 289), Fraction(1156, 3125))
>>> cube = orthogonal_filtration_moments(Lattice("square", ((1, 0), (0, 1))))
>>> cube.effective_rank, len(cube.stages)
(Fraction(2, 1), 1)
>>> dominant = orthogonal_filtration_moments(Lattice("rectangle", ((1, 0), (0, 100))))
>>> dominant.effective_rank
Fraction(10201, 10001)

```

Uniform positive rational metric rescaling multiplies all
stage means by the factor and variances by its square.
The original canonical flag, the shares and the effective
rank are unchanged. Permuting axes relabels the groups but
leaves these numerical quantities unchanged.

## 4. Verification and limits

The implementation uses the existing rational canonical
filtration and exact whole-cell moments, checks the coordinate
partition, strict weight order, tied groups and squared
covolume ledger, and reconciles the sums. Tests independently
compare small-rank canonical polygon vertices and determinants,
integrate stage and mixed polynomials exactly, and check
category-equation chain incidence, scale and permutation laws,
isotropic and dominant-axis examples and invalid charts.

The dense Gram and explicit canonical stage bases still
have a computational cost. This is an elementary local
orthogonal derivation, with no new dependency, performance
claim. Independence of quotient errors in general oblique lattices
is not assumed.

The [Lean concentration model](../lean/LatticeConcentration.lean)
proves the finite integer effective-rank bounds from pairwise squared
differences and additivity over supplied blocks. Rational clearing,
canonical geometry, integration and independence remain external.
Use `p.verify(lattice)` to replay a supplied exact immutable profile
against the actual lattice before using its scores in later search.

Run the example with:

```bash
python -m lattice_filtration_equations.filtration_concentration
```

**Python example source:** [`filtration_concentration.py`](../src/lattice_filtration_equations/filtration_concentration.py)
