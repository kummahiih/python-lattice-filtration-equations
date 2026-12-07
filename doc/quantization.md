# CXXVII — Quantization error and normalized second moments

## 1. Quantization in the lattice cell

For a positive-rank Euclidean lattice $L$ in its real span,
nearest-point quantization replaces a target by a closest lattice
point. On the centered Voronoi cell $V$, the squared error is the
squared norm relative to the origin. Cell-face ties do not affect
the integral. Write $v$ for the covolume and $n$ for the rank.
The normalized second moment is

```math
G(L)=\frac{1}{n v^{1+2/n}}\int_V\lVert x\rVert^2 dx
=\frac{\mathbb E[D]}{n v^{2/n}}.
```

Here $D$ is the squared nearest-point distance under uniform
continuous volume on the cell. The mean squared error, its mean
per dimension and its dimensionless normalized moment are three
different quantities. This is not a discrete shell probability
or a covering radius.

For the supplied orthogonal basis with rational Gram diagonal
$g_i\gt 0$, [CXXIV](distance-moments.md) gives
$\mathbb E[D]=\sum_i g_i/12$. The squared covolume is
$\det G=\prod_i g_i$. Consequently

```math
G(L)=\frac{\sum_i g_i}{12n(\prod_i g_i)^{1/n}}.
```

The same formula follows by integrating the squared Euclidean
norm on the rectangular cell with side lengths $\sqrt{g_i}$.

## 2. Exact positive-root representation

Even for rational Gram entries, the normalized moment need not
be rational. The API represents it by its positive rational
nth power and its degree $n$:

```math
G(L)^n=\frac{(\sum_i g_i/(12n))^n}{\prod_i g_i}.
```

No numerical root is required. This represents one positive
real number uniquely, although the degree is not necessarily
minimal. Two values are compared by raising them to the least
common multiple of their degrees; positivity preserves ordering.
An exact positive rational is treated as a root of degree one.
Dataclass equality compares the representation, while the compare
method tests value equality even across different degrees.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.quantization import orthogonal_quantization
>>> q = orthogonal_quantization(Lattice("rectangle", ((1, 0), (0, 4))))
>>> q.mean_squared_error, q.mean_squared_error_per_dimension, q.squared_covolume
(Fraction(5, 12), Fraction(5, 24), Fraction(4, 1))
>>> q.normalized_second_moment.compare(F(5, 48))
0
>>> z = orthogonal_quantization(Lattice("irrational moment", ((1, 0), (0, 2))))
>>> m = z.normalized_second_moment
>>> m.radicand, m.degree
(Fraction(1, 128), 2)
>>> m.compare(F(1, 12)), m.compare(F(9, 100))
(1, -1)

```

## 3. Orthogonal anisotropy and scaling

The arithmetic-geometric mean inequality for positive $g_i$ gives

```math
G(L)\ge\frac1{12}.
```

Equality holds if and only if all squared axis lengths are equal.
Thus the cubic lattice minimizes the normalized moment within
the orthogonal class of a given rank. This is not an optimality
statement among arbitrary lattices.

Uniform rescaling of the Gram by a positive rational factor $a$
multiplies the mean squared error and the mean per dimension
by $a$, and the squared covolume by $a^n$. The exact radicand
and degree of the normalized moment are unchanged. Axis
permutations also leave these quantities unchanged.

```pycon
>>> scaled = orthogonal_quantization(Lattice("scaled", ((9, 0), (0, 36))))
>>> scaled.mean_squared_error == 9*q.mean_squared_error
True
>>> scaled.normalized_second_moment == q.normalized_second_moment
True
>>> cube = orthogonal_quantization(Lattice("cube", ((3, 0), (0, 3))))
>>> cube.normalized_second_moment.compare(F(1, 12))
0

```

The [covering-radius certificate](packing-covering.md) from
CXXVI also gives an exact relation in this class: the squared
covering radius is three times the mean squared error. The
radius describes a worst case, not an average.

## 4. Verification and limits

Tests independently integrate the squared norm on physical
rectangular cells with rational side lengths using the existing
SymPy dependency. They check the squared covolume against the
typed lattice determinant, normalization, equal-axis and
anisotropic cases, exact irrational-root comparisons, rescaling,
permutation and invalid inputs. The covering-radius identity
is checked against CXXVI.

The API requires a typed lattice in an orthogonal chart. It
does not discover a basis, solve nonorthogonal quantization,
or provide general algebraic-number arithmetic. Exact rational
powers can have large bit sizes. No speedup is claimed, and no
new dependency or Lean theorem is introduced. This chapter is
an elementary local derivation; the
[continuation plan](continuation-prompt.md) records related
literature as reading leads rather than audited reconstructions.

Run the example with:

```bash
python -m lattice_filtration_equations.quantization
```

**Python example source:** [`quantization.py`](../src/lattice_filtration_equations/quantization.py)
