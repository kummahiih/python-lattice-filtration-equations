# LXXI. Rectangular tensor squares and affine-chart minors

Source: the structural part of Definition 16.3, equation (16.1),
and Section 21.1 (21.1–21.4, pinned PDF pp. 128–131). Prerequisites
are the Weyl modules and isotypic decomposition from §20, the
ordered criterion 20.6, and the lattice intersection in 15.11(b).
Only structural claims are carried forward.

## The shape labels and elementary maps

Use a rectangle with $m$ columns of length $g$ in an alphabet
of size $\delta$. A label $\alpha$ is a partition with at most
$\min(g,\delta-g)$ rows and at most $m$ columns. Its nonzero
column lengths are $c_1,c_2,\ldots$ in decreasing order; pad
with zeros. Replace the two columns of length $g$ at position
$i$ by lengths $g-c_i$ and $g+c_i$. Equivalently, the first
$g$ parts of the target are the complements of the reversed
padded first $g$ parts of $\alpha$ in $2m$; the remaining
parts are those of $\alpha$ padded on the right. Thus the
targets are distinct, and the first $g$ parts sum to
$2gm-\lvert\alpha\rvert$.

On a pair of exterior $g$-vectors define the elementary map
$\pi_c$ by exterior comultiplication of the first into
degrees $g-c,c$, followed by wedging its degree-$c$ factor
on the left of the second vector. Multiply by $(-1)^{c(g-c)}$.
Tensor these maps at the $m$ positions, and regroup the exterior
factors in target order. Restrict to the Weyl tensor square
and orthogonally project onto the target Weyl module to obtain
$R_\alpha$. Its associated highest tensor $\sigma_\alpha$
is the adjoint image of the distinguished target vector.

## The affine-chart polynomial

A rectangular chart matrix $u$ gives a lower block
unitriangular matrix $\gamma_u$, with all diagonal entries
one. Its nonidentity block squares to zero even when multiplied
with a different such block, so $\gamma_u\gamma_w=\gamma_{u+w}$.
Write $\xi(u)$ for the wedge of its first $g$ columns.
The pure tensor powers of these chart vectors span the
rectangle module: the chart is dense in the Grassmannian,
and a linear functional vanishing on all these powers also
vanishes on the whole orbit spanning the module.

Pairing $\sigma_\alpha$ against the chart powers at $u$ and
$v$ can be done in the ambient exterior tensors using the
adjoint and equivariance. Shift both charts by $-u$. In the
adjoint action the transposed shift fixes the target top
flags, so only the difference $w=v-u$ remains. For a transfer
of $c$ entries there is just one term of the comultiplication
with first factor the top flag of degree $g-c$. The second
factor pairs with the top flag of degree $g+c$ by taking the
minor of $w$ in its first $c$ rows and last $c$ columns.
The exterior sign is $(-1)^{c(g-c)}$, cancelling the chosen
sign of the map. The pairing is the product of those minors,
one per column, with the size-zero minor one. This polynomial
has degree $\lvert\alpha\rvert$ and is not identically zero.

For the converse, a highest vector is fixed under upper
unipotent matrices. Its polynomial on the two charts is
invariant under simultaneous translation by the adjoint
relation, so it is a polynomial only in $w$. In the block
action, a diagonal block change multiplies the chart wedge
by the determinant of its first block and sends $w$ to
the lower block times $w$ times the inverse first block.
Invariance under the unipotent blocks consequently permits
adding earlier rows to later rows and later columns to
earlier columns, preserving every specified minor. On the
open set where the minors are nonzero these operations
eliminate the matrix to anti-diagonal pivots starting at
the top right. There is a single diagonal orbit of these
pivot matrices. The weight character forces the polynomial
there to be a Laurent monomial; successive minors express
each pivot as the ratio of neighboring minors, up to sign.

The minors are distinct irreducible generic determinants.
Since their resulting monomial is a nonzero polynomial on
the full chart, all exponents of the minors are nonnegative.
Their cumulative exponents are the parts of a partition
with at most the allowed number of rows. The degree in the
top-right entry is its largest part: each minor has degree
one there, products add degrees, and the leading coefficients
are nonzero polynomials. Since each entry of the chart wedge
is multilinear, the rectangle power gives degree at most $m$
in each individual chart entry, so the largest part is at
most $m$. The span property then identifies the original
highest vector with a scalar multiple of the corresponding
$\sigma_\alpha$. This is an invariant-theory deduction,
not a test of minor equality in a finite example.

## Apply the ordered criterion

The maps $R_\alpha$ are nonzero by the affine-chart polynomial;
cross-adjoint composites vanish for distinct targets. Their
joint kernel is zero since any nonzero subrepresentation of
it would contain a highest vector. Each such highest vector
is a multiple of an adjoint highest tensor, and the pairing
of its image with the target highest vector is the squared
norm of that adjoint tensor, not zero. Strictly lower target
in dominance implies greater partition size or, at equal size,
lower lexicographic target. Thus increasing partition size
and decreasing lexicographic target at a tie is the needed
order. The projected elementary map is $R_\alpha$ by
definition, so all of 20.6 applies.

Each component of a form is its composite with the adjoint
divided by the corresponding positive squared scale.
Uniqueness follows from the orthogonal direct sum and
surjectivity on each block. Interchanging the two inputs
must scale each map since its target occurs with multiplicity
one. On chart points this changes $w$ to $-w$, giving the
sign $(-1)^{\lvert\alpha\rvert}$. A symmetric form therefore
has exactly zero odd components. In the empty partition
the elementary permutation fixes the Cartan module, which
is spanned by symmetric tensor powers; the projected map
is the Cartan projection.

For the highest orbit assertion over the field of the
lattice, suppose $y$ is nonzero and its tensor square lies
in the Cartan module. Expand $y$ in the first exterior
factor against independent remaining factors. The transfer
of one exterior entry from factor one to factor $m+1$
vanishes on the Cartan module because it vanishes on each
decomposable pure power. Independence of the paired
remaining factors yields vanishing for every pair of
first-factor exterior vectors. Their joint smallest
supporting subspace is the span of their contractions
against alternating covectors of degree $g-1$: a covector
annihilates that span exactly when its interior product
with each vector vanishes, and an adapted basis then
locates each vector in the exterior power of the span.
Applying the same contractions to the transfer equations
shows that wedging any vector of the span with each
first-factor vector gives zero. In an adapted basis this
requires all basis axes of the span as factors, so the
span has dimension at most $g$. Nonvanishing gives
dimension at least $g$. Its degree-$g$ exterior power is
a line and symmetry forces $y$ into its $m$-th tensor
power. Intersect the supporting subspace with the input
lattice to get the saturated rank-$g$ module. The exact
lattice intersection then follows from 15.11(b), not
from the chart computation.

## Exact controls

The exterior computation and difference-minor computation
below are independent formulas at fixed chart points over
the rationals. A reversed sign changes the result despite
identical exterior routing; a nonzero rank-one difference
can survive the size-one transfer but vanish at size two.

    >>> from lattice_filtration_equations.tensor_square_chart import difference_minors, highest_coefficient
    >>> u, v = ((1, 2), (3, 5)), ((3, 1), (6, 9))
    >>> difference_minors(u, v)
    (1, -1, 11)
    >>> tuple(highest_coefficient(u, v, c) for c in range(3))
    (1, -1, 11)
    >>> highest_coefficient(u, v, 1, include_map_sign=False)
    1

Lean checks the size-two determinant parity. It does not formalize
the invariant-theory classification or the saturation argument.
Run `python -m lattice_filtration_equations.tensor_square_chart`.

**Python example source:** [`tensor_square_chart.py`](../src/lattice_filtration_equations/tensor_square_chart.py)
