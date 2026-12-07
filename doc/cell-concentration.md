# CXXIII — Fundamental-cell concentration in orthogonal lattices

## 1. Lattice cell and fractional inset

Let $L=\bigoplus_{i=1}^n\mathbb Z b_i$ have a positive-rank orthogonal
basis, with Gram matrix $G=\mathrm{diag}(g_1,\ldots,g_n)$ and $g_i\gt 0$.
In the orthonormal directions $b_i/\sqrt{g_i}$ the centered cell has
side lengths $a_i=\sqrt{g_i}$.

The centered coefficient cube with coordinates between $-1/2$ and
$1/2$ maps to the Voronoi cell: minimizing the squared distance to
an integral coefficient vector separates into independent nearest
integer choices on each coordinate, since the Gram is diagonal.
Ties occur only on cell faces of zero volume. Thus the cell volume is
the covolume $\prod_i a_i=\sqrt{\det G}$.

Take a common fractional inset $0\le t\le 1/2$ from each side of
every axis, measured against the full axis length. The retained
interval along axis $i$ has length $(1-2t)a_i$. Dividing the product
of retained lengths by the original cell volume gives

```math
p_{\mathrm{central}}=\frac{\prod_i(1-2t)a_i}{\prod_i a_i}=(1-2t)^n,
\qquad p_{\mathrm{boundary}}=1-(1-2t)^n.
```

These are continuous volume fractions, or probabilities for a point
uniform with respect to volume on the centered Voronoi cell.
The boundary event is being outside the retained central box, not
being exactly on a face. At $t=0$ the boundary fraction is zero;
at $t=1/2$ the retained singleton has zero volume because $n\gt 0$.

The cancellation makes the fractions rational for rational $t$ even
when some $a_i$ are irrational. An absolute Euclidean inset is a
different event and can require algebraic-number arithmetic; it is
not implemented here.

## 2. Exact examples and dimension

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.cell_concentration import orthogonal_cell_concentration
>>> l = Lattice("orthogonal", ((F(2,3), 0), (0, 7)))
>>> result = orthogonal_cell_concentration(l, F(1, 4))
>>> result.central_fraction, result.boundary_fraction
(Fraction(1, 4), Fraction(3, 4))
>>> z = Lattice("Z^10", tuple(tuple(int(i == j) for j in range(10)) for i in range(10)))
>>> result = orthogonal_cell_concentration(z, F(1, 20))
>>> result.central_fraction
Fraction(3486784401, 10000000000)
>>> result.central_fraction + result.boundary_fraction
Fraction(1, 1)

```

For the common inset $t=1/20$, the central fraction of the unit
integer lattice in rank $n$ is $(9/10)^n$. It tends to zero as
$n$ grows. The central box remains convex and nonempty at every
finite rank; volume concentration is not a topological hole.
For the same fractional inset, permuting axes or uniformly
rescaling the metric has no effect on the fractions.

An independent check uses inclusion–exclusion for the union of
coordinate boundary strips. Under uniform cell volume, coordinates
are independent, and each strip has probability $2t$. Consequently

```math
p_{\mathrm{boundary}}=\sum_{k=1}^n(-1)^{k+1}{n\choose k}(2t)^k.
```

The tests use this independent calculation and explicit rectangular
volumes with rational side lengths. They also check scaling,
permutation, endpoints, and rejection of unsupported inputs.

## 3. Implementation and scope

The API accepts the existing typed `Lattice` with diagonal rational
Gram matrix and an integer or `Fraction` inset. It rejects floats,
booleans and nonorthogonal supplied bases rather than assuming a
basis change exists. A lattice that has an orthogonal basis but is
given in a nonorthogonal chart must first be supplied with a certified
orthogonal chart.

The computation inspects the Gram off-diagonal entries and performs
one exact rational exponentiation. It does not enumerate vertices
or lattice vectors, sample points, construct a general convex body,
or claim a measured speedup. The input is the existing dense typed
Gram representation; its construction and the bit sizes of exact
powers still matter.

This is an elementary local derivation, not a reconstruction of a
specific external theorem. The [Lean finite ledger](../lean/LatticeConcentration.lean)
proves monotonicity of the cleared central fraction and the complement
identity, not the underlying real box volume formula. For related reading
leads and subsequent distance moments see the
[continuation plan](continuation-prompt.md).

Run the example with:

```bash
python -m lattice_filtration_equations.cell_concentration
```

**Python example source:** [`cell_concentration.py`](../src/lattice_filtration_equations/cell_concentration.py)
