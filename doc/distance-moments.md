# CXXIV — Squared nearest-lattice-point distance concentration

## 1. Uniform volume on an orthogonal lattice cell

Use the positive-rank orthogonal lattice and centered Voronoi cell
from [CXXIII](cell-concentration.md), with positive rational Gram
diagonal entries $g_i$. A uniform point in this cell has independent
coefficient coordinates $U_i$ uniform on the interval from $-1/2$
to $1/2$. The orthogonal nearest-integer argument gives the squared
nearest-lattice-point distance

```math
D=\sum_{i=1}^n g_i U_i^2.
```

The origin is a nearest lattice point throughout the cell (ties
are on null boundaries). This is continuous cell volume, not a
uniform distribution on lattice vectors or a discrete Gaussian.

Direct integration on the unit-length coefficient interval gives

```math
\mathbb E[U_i^2]=\int_{-1/2}^{1/2}u^2 du=\frac1{12},
\qquad \mathbb E[U_i^4]=\frac1{80}.
```

Hence the variance of $U_i^2$ is $1/80-1/144=1/180$.
Independence gives zero cross-covariances, so

```math
\mu=\mathbb E[D]=\frac{\sum_i g_i}{12},
\qquad \sigma^2=\mathrm{Var}(D)=\frac{\sum_i g_i^2}{180}.
```

The squared distance lies between zero and $\sum_i g_i/4$.
All these quantities are rational, even for irrational basis lengths.

## 2. Certified shell probability bounds

For a strictly positive exact half-width $\delta$ in squared-length
units, define the open squared-distance shell by
$|D-\mu|\lt\delta$. Its complement is the event $|D-\mu|\ge\delta$.
On this complement, $(D-\mu)^2\ge\delta^2$. Integrating that
inequality against uniform cell volume proves Chebyshev's bound

```math
\Pr(|D-\mu|\ge\delta)\le
\min\left(1,\frac{\sigma^2}{\delta^2}\right).
```

The inside probability is at least one minus the outside bound.
If the half-width strictly exceeds both distances from the mean to
the support endpoints, the outside event is empty and its bound is
zero. These are bounds, not exact probabilities in general. The
half-width is not a Euclidean radial thickness.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.distance_moments import orthogonal_distance_moments, orthogonal_distance_shell
>>> l = Lattice("rectangle", ((1, 0), (0, 4)))
>>> m = orthogonal_distance_moments(l)
>>> m.mean, m.variance, m.maximum
(Fraction(5, 12), Fraction(17, 180), Fraction(5, 4))
>>> b = orthogonal_distance_shell(l, F(1, 2))
>>> b.inside_lower_bound, b.outside_upper_bound
(Fraction(28, 45), Fraction(17, 45))
>>> orthogonal_distance_shell(l, 1).outside_upper_bound
Fraction(0, 1)

```

## 3. Dependence on rank and anisotropy

For the unit integer lattice the mean is $n/12$ and variance $n/180$.
The relative standard deviation is $2/\sqrt{5n}$. With a relative
half-width $a\gt 0$, taking $\delta=a\mu$ bounds the outside
probability by

```math
\min\left(1,\frac{4}{5na^2}\right).
```

The implementation also uses the support check above, which may
give a smaller bound. For fixed $a$, concentration around the mean
increases in the sense that this upper bound tends to zero as
rank grows. This does not contradict the concentration near cell
faces in CXXIII.

For a general orthogonal Gram, the relative variance is

```math
\frac{\sigma^2}{\mu^2}=
\frac45\frac{\sum_i g_i^2}{(\sum_i g_i)^2}.
```

Equal squared axis lengths minimize this expression at fixed rank,
by Cauchy–Schwarz. If a few axes dominate the sum, rank alone is not
a sufficient predictor of concentration.

```pycon
>>> z = Lattice("Z^20", tuple(tuple(int(i == j) for j in range(20)) for i in range(20)))
>>> m = orthogonal_distance_moments(z)
>>> m.mean, m.variance
(Fraction(5, 3), Fraction(1, 9))
>>> orthogonal_distance_shell(z, m.mean/2).outside_upper_bound
Fraction(4, 25)

```

## 4. Verification and limits

The tests integrate the complete multivariate polynomial for $D$
and its square independently using the existing SymPy dependency.
They check explicit shell bounds, clipping, support, exact output
types, rank dependence, anisotropy, permutation, uniform metric
rescaling and rejected inputs. Under rescaling of the Gram by a
positive rational factor, the mean and squared-distance half-width
scale by that factor and the variance by its square; the resulting
probability bounds are unchanged.

The API requires the supplied typed lattice basis to be orthogonal.
It does not discover a new basis or solve a nonorthogonal closest
point problem. It is an elementary local derivation, with no external
theorem reconstruction. The [Lean finite ledger](../lean/LatticeConcentration.lean)
proves grouped sums and the finite weighted event inequality, not
continuous integration or the real probability theorem.
The implementation neither enumerates lattice vectors nor samples
points; the dense Gram validation and exact arithmetic still have
a cost. Exact discrete shell counts are a separate next chapter.

Run the example with:

```bash
python -m lattice_filtration_equations.distance_moments
```

**Python example source:** [`distance_moments.py`](../src/lattice_filtration_equations/distance_moments.py)
