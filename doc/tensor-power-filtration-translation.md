# LXXIV. Tensor-power filtrations and minimal isotypic components

Source: pinned PDF pp. 161–162. The proof uses the conclusion
of the ordered criterion (Definition 20.5, Theorem 20.16),
not extra hypotheses of Proposition 20.6. Neither the
transference proposition nor weighted flags are prerequisites
to this block.

## Compose in lexicographic block order

First apply the decomposition maps for $X$, tensoring each
with the identity on the fixed Weyl factor; then decompose each
resulting block with its own weak Weyl filtration. This is a
composition of isomorphisms into direct sums. The elementary
maps compose in exactly the same order, but integral agreement
must be proved on the term selected by the pair of indices.

Fix $(\kappa,\alpha)$ and a vector killed by every later
pair. For later $\kappa'$ all its inner components vanish,
so injectivity of that inner decomposition kills the whole
outer component. Choosing independent coordinates in the
fixed first factor makes this vanishing equivalent to each
coefficient vector lying in the kernel of every later
outer map. Thus the current outer $R_\kappa$ and
$\pi_\kappa$ agree on every coefficient. At this common
image, the inputs to all later inner maps for the current
outer block vanish; so its current inner maps also agree.
This proves ordered integrality, not global agreement between
the ambient map and its restriction followed by projection.

## Pick the last nonzero occurrence of a minimal shape

An isotypic component of shape $\lambda$ is nonzero and
every strictly lower shape vanishes (incomparable nonzero
shapes are allowed). Within the $\lambda$-part pick the last
index that detects it. The ordered condition applies to
that component because all later maps kill it. The elementary
map for that index can only see isotypic shapes present in
the ambient tensor of shape $\lambda$; all are at most
$\lambda$ in dominance by (20.1). Consequently it sees
nothing from greater or incomparable shapes, and all lower
components were assumed absent. This yields a common nonzero
value of the two maps on the full vector. Do not select the
last map on the full vector or sort all shapes by a total
order instead of using minimality in dominance.

## Iterate without accumulating the wrong norm bound

Use the identity triple at one factor. For each further
factor, always put the same $V_\nu$ first in the two-factor
filtration. Its dimension factor $d(\nu)$ bounds the squared
norm of the inner map regardless of the right-hand shape.
Operator norm submultiplicativity therefore gives
$d(\nu)^{j-1}$, not a product of growing shape dimensions.
Dominance is additive and every intermediate shape has the
same positive total degree as its tensor product, so it
remains nonzero. The final shape is at most $j\nu$.

## Exact ordered-kernel controls

The test model uses two outer blocks and two inner rows in
each block. The decomposition rows read four coordinates.
An elementary row can add later values in the same outer
block and in a later outer block. Omitting the second
inner row of a later outer block would admit a wrong
earlier output even when the first row of that block is
zero. This is a finite local arithmetic control; the
representation and norm deductions are the arguments above.

    >>> from lattice_filtration_equations.tensor_power_filtration import lexicographic_composition, agreement_on_ordered_term
    >>> lexicographic_composition((1, 0, 0, 5))
    ((1, 0, 0, 5), (6, 5, 5, 5))
    >>> agreement_on_ordered_term((1, 2, 0, 0), 1)
    True
    >>> agreement_on_ordered_term((1, 0, 0, 5), 0)
    Traceback (most recent call last):
    ...
    ValueError: A later pair detects this vector

The Lean slice checks the cancellation of all three later
scalar contributions in the first position of this model.
It does not prove that the inner decomposition is injective
for a general representation.

Run `python -m lattice_filtration_equations.tensor_power_filtration`.

**Python example source:** [`tensor_power_filtration.py`](../src/lattice_filtration_equations/tensor_power_filtration.py)
