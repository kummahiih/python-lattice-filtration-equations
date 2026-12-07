# LXVIII. Ordered weak Weyl components and tableau tests

Start in dimension two with the tensor square of the standard
space. Averaging with the swap gives its symmetric projection.
On the integral tensor $e_{12}$ this has middle coefficients
$1/2$, so it is **not** an integral map on the whole tensor
lattice. On the first filtered term, the kernel of exterior
multiplication, it agrees with the identity. Thus the rational
component map and the elementary integral map can agree on
the correct term without agreeing on the whole lattice.

```py
>>> from lattice_filtration_equations.weak_weyl_criterion import exact_control
>>> r = exact_control()
>>> tuple(int(x) for x in r.component_scales_squared), r.cross_blocks_zero, r.projectors_sum_to_identity
((1, 2), True, True)
>>> r.routing_prefix_correct, r.integral_on_first_term, r.integral_everywhere
(True, True, False)
>>> r.wrong_same_support, r.wrong_cross_zero
(True, False)

```

The example is checked using the actual Gram adjoints: symmetric
coefficients are written in the basis $(e_{11},e_{12}+e_{21},e_{22})$
of Gram $\mathrm{diag}(1,2,1)$. The alternating row is $(0,1,-1,0)$
with target exterior Gram one. Replacing it by $(0,1,1,0)$ gives
the same support but breaks the cross-block equality. The
category residual selects the earlier named component by removing
the later one. It does not assert that the two maps are orthogonal.

## Definitions 20.4–20.5: ordered agreement

In the [pinned source, printed pp. 122–124](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf),
an elementary natural map is a composition, up to sign, of
tensor products of exterior product, comultiplication and
permutations. These formulas are integral in exterior bases
and equivariant, whereas rational equivariant projections need
not preserve the full integral lattice.

A weak Weyl filtration specifies ordered triples of a shape
$\lambda(\alpha)$, an equivariant map $R_\alpha$ to its Weyl
module, and an elementary natural map $\pi_\alpha$ to the
corresponding ambient tensor space. First, the tuple of
$R_\alpha$ must be a decomposition isomorphism. Second,
$R_\alpha=\pi_\alpha$ only on the intersection $X_{\le\alpha}$
of the kernels of all later $R_\beta$. Thus the induced lattice
quotient maps into the Weyl lattice with full field rank,
identifying it with a finite-index submodule, not necessarily
the whole Weyl lattice.

## Proposition 20.6: two steps, orthogonal then integral

Let all $R_\alpha$ be nonzero and equivariant. Assume
$R_\alpha R_\beta^*=0$ for different indices and that their
common kernel is zero. Assume strictly lower shapes occur
later. Finally assume $\mathrm{pr}_{\lambda(\alpha)}\pi_\alpha-R_\alpha$
is a linear combination of later maps with the same shape.

By equivariance of adjoints and scalar endomorphisms from
[Fact 20.2](weyl-weights-translation.md), $R_\alpha R_\alpha^*$
is a scalar $\Pi_\alpha$. It is positive: on an input with
nonzero adjoint the defining quadratic form is positive.
For $x=R_\alpha^*y$ one has
$\lVert x\rVert^2=\Pi_\alpha\lVert y\rVert^2$ and
$R_\alpha x=\Pi_\alpha y$. Thus on the image $I_\alpha$
the map is onto and scales norm by $\sqrt{\Pi_\alpha}$.
The cross equalities give orthogonality of the images and
vanishing of every other component. They span $X$ since any
vector orthogonal to them is in the common kernel. Therefore
the ordered terms are the corresponding partial sums, and
the norm calculation transports to every place by the
orthonormalizing isometries of Remark 20.3.

On $I_\beta$ with $\beta\le\alpha$ the later components
vanish, so the projection of $\pi_\alpha$ to its target Weyl
module equals $R_\alpha$ by the third assumption. If
$\pi_\alpha(I_\beta)$ is nonzero, its highest weight must be
at most $\lambda(\alpha)$ by (20.1). Strictly lower would
put $\beta$ after $\alpha$. Equality leaves the unique copy
of that Weyl module inside its ambient tensor space, because
the top weight space there is one-dimensional. The elementary
map therefore already lands in that copy on the ordered
term, proving the integral agreement.

The ordinary proof can reuse exactly the same adjoint,
common-kernel and dominance arguments without graph syntax.
Neither finite matrix support nor the example proves the
general irreducibility input or the source's higher-dimensional
criterion.

## Definition 20.7 and Fact 20.8: compare prefixes, not just totals

Read columns from **right to left**. A column on the left has
at least as many entries; comparison of its first entries to
the right column certifies weak increase along rows, not
inclusion of their index sets. On tableaux of equal shape
and weight, dominance of all column prefixes implies the
stated lex comparison at the first differing column, since
earlier columns cancel.

The threshold for being a dominant tableau relative to a
starting shape is stricter than checking the final weight.
Take a two-box row with left entry 1 and right entry 2.
It is semistandard and its final weight $(1,1)$ is a shape,
but its first right-to-left prefix from zero is $(0,1)$.

>>> from lattice_filtration_equations.weak_weyl_criterion import tableau_order_control
>>> t = tableau_order_control()
>>> t.prefixes_from_zero
((0, 0), (0, 1), (1, 1))
>>> t.semistandard, t.final_shape, t.dominant_from_zero, t.dominant_from_one
(True, True, False, True)
>>> t.reversed_prefix_below
True

Fact 20.8 uses the imported character formula counting
semistandard tableaux of each weight, and the Schur product
expansion over dominant tableaux. The source's suffixes in
left-to-right indexing are precisely the prefixes used here.
By the isotypic decomposition and independence of Schur
characters, the coefficient of a shape is both that count and
the dimension of the space of equivariant maps to the shape.
With one column this is the Pieri multiplicity-one case, for
adding a vertical strip. The finite prefix example checks the
predicate, not the imported character formula.

Local Lean verifies the two-slot norm arithmetic in integer
coordinates and that the symmetric numerator is even on the
alternating kernel. It does not construct an integral filtration
of a general tensor representation.

Run `python -m lattice_filtration_equations.weak_weyl_criterion`.

**Python example source:** [`weak_weyl_criterion.py`](../src/lattice_filtration_equations/weak_weyl_criterion.py)
