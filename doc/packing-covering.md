# CXXVI — Exact packing and covering radii of orthogonal lattices

## 1. Definitions and scope

Let $L$ be a positive-rank lattice in its real span with an orthogonal
basis $b_i$ and positive rational Gram diagonal entries $g_i$.
The packing radius $r_{\mathrm{pack}}$ is the largest radius for
which balls centered at distinct lattice points have disjoint
interiors. The covering radius $r_{\mathrm{cover}}$ is the
smallest radius for which the closed balls centered at lattice
points cover the real span. In particular this is not coverage
of a larger ambient space when the lattice has smaller rank.

## 2. Packing radius

Every nonzero integral coefficient tuple $z$ has some nonzero
coordinate, and therefore

```math
\lVert z\rVert_G^2=\sum_i g_i z_i^2\ge\min_i g_i.
```

Here the norm is the norm of the represented lattice vector.
A coordinate unit on a shortest axis attains the lower bound.
The distance between distinct lattice points is the norm of
their nonzero difference. Thus open balls of radius half the
shortest length cannot intersect, by the triangle inequality.
Any larger radius yields an intersection around the midpoint
of a shortest pair. Consequently

```math
r_{\mathrm{pack}}^2=\frac{\min_i g_i}{4}.
```

## 3. Covering radius

Given any real coefficient tuple $x$, round each coordinate to
a nearest integer $z_i$. Orthogonality gives both the nearest
point and a universal bound:

```math
\mathrm{dist}(x,L)^2=\sum_i g_i(x_i-z_i)^2
\le\frac{\sum_i g_i}{4}.
```

At the coefficient tuple with every coordinate equal to $1/2$,
every integral tuple has each coordinate difference at least
$1/2$ in absolute value. Equality is attained at the origin
and the other corners of the corresponding translated unit
coefficient cube (the nearest lattice points are the tuples
with coordinates zero or one). This is a corner of the
centered Voronoi cell in [CXXIII](cell-concentration.md).
It attains the universal bound, so

```math
r_{\mathrm{cover}}^2=\frac{\sum_i g_i}{4}.
```

This is also the maximum squared nearest-point distance from
[CXXIV](distance-moments.md), not its mean.

## 4. Replayable exact certificates

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.packing_covering import orthogonal_radii
>>> l = Lattice("rectangle", ((4, 0), (0, F(2, 3))))
>>> c = orthogonal_radii(l)
>>> c.packing_squared, c.covering_squared
(Fraction(1, 6), Fraction(7, 6))
>>> c.shortest_vector, c.covering_target
((0, 1), (Fraction(1, 2), Fraction(1, 2)))
>>> c.verify()
True
>>> from lattice_filtration_equations.euclidean_minima import successive_minima, closest_point
>>> successive_minima(l).squared_minima[0] == 4*c.packing_squared
True
>>> closest_point(l, c.covering_target).distance_squared == c.covering_squared
True

```

The verifier rechecks the supplied orthogonal chart, the two
universal bounds and the exact attaining witnesses. It rejects
altered radii, zero or nonminimal shortest vectors, noncorner
covering targets, malformed coordinates and unsupported charts.
Other shortest axes and signed centered corners are valid.
The returned values are squared radii, so irrational radii
do not require numerical square roots.

Independent tests use the existing bounded exact shortest-vector
and closest-point algorithms in ranks one through four, shell
counts from [CXXV](shell-counts.md), and the support maximum of
CXXIV. They also verify packing contact at the shortest-vector
midpoint and covering ties at a cell corner.

## 5. Dimension and rescaling

For the unit integer lattice of rank $n$, the squared packing
radius remains $1/4$ while the squared covering radius is $n/4$.
Their squared ratio is $n$. More generally,

```math
\frac{r_{\mathrm{cover}}^2}{r_{\mathrm{pack}}^2}
=\frac{\sum_i g_i}{\min_i g_i}\ge n.
```

Equality holds precisely when all squared axis lengths are equal.
This compares orthogonal lattices only; it is not an optimal
packing or covering claim among all lattices.
Uniform metric rescaling multiplies both squared radii by the
same factor and leaves the ratio unchanged.

The computation uses exact rational arithmetic and checks the
supplied dense Gram matrix. It needs no enumeration of vertices
or lattice vectors, or search for a different basis. This is a
local mathematical derivation and executable certificate, not
an additional Lean formalization or a measured speedup.

Run the example with:

```bash
python -m lattice_filtration_equations.packing_covering
```

**Python example source:** [`packing_covering.py`](../src/lattice_filtration_equations/packing_covering.py)
