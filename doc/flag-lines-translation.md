# LXIV. Shared-basis flags, Weyl lattices and their rank-one lines

Take $U=\mathbb Z^2$ with Gram $\mathrm{diag}(1/4,4)$
and shape $(2,1)$. Its columns have lengths $1,2$ in
the paper's increasing order. The saturated chain
$W_1=\mathbb Ze_1\subset W_2=U$ gives the flag tensor
$e_1\otimes(e_1\wedge e_2)$. The first factor has
squared norm $1/4$, and the second has squared norm
$1$ because it measures the full Gram determinant.
The product squared norm is $1/4$, so the flag line
has degree $\ln2$. This matches
$\deg W_1+\deg W_2=\ln2+0$.

For a separate control take two shapes $\omega_1$.
Both $e_1$ and $e_2$ are flags of the first fundamental
shape, but their product $e_1\otimes e_2$ is not in the
span of $w\otimes w$. Every such square is fixed
by the swap of tensor factors, whereas that cross
tensor is not fixed. The symmetric cross term
$e_1\otimes e_2+e_2\otimes e_1$ is fixed and is in
the span by polarization of a square; in the symmetric
power *quotient* it maps to twice a monomial. This
distinguishes an integral symmetric tensor submodule
from the quotient, not just two names for one module.

    >>> from lattice_filtration_equations.flag_lines import flag_line_witness, flag_product_control
    >>> columns, norm_sq, degree_factor = flag_line_witness()
    >>> columns, str(norm_sq), int(degree_factor)
    (((1, ('column:0',)), (2, ('column:1',))), '1/4', 4)
    >>> flag_product_control()
    (False, True, 2)

The degree factor is $\exp(2\deg)$ for this line over
$\mathbb Q$. In the second result the ordered mixed tensor
is not symmetric, its polarization is symmetric, and the
coefficient of the mixed monomial in the quotient is two.

## Definition 15.10: shape and choice of ambient tensor product

A shape $\nu=(\nu_1,\ldots,\nu_\delta)$ is a decreasing
sequence of nonnegative integers. With $\nu_{\delta+1}=0$,
the multiplicity $a_g=\nu_g-\nu_{g+1}$ counts columns
of length $g$, and $\nu=\sum_g a_g\omega_g$ where
$\omega_g$ has $g$ ones followed by zeroes. The column
lengths $c_i$ in increasing order define the ambient
tensor product

$$
T_\nu(U)=\bigotimes_i\bigwedge^{c_i}U.
$$

The evaluation on a polygon is the linear combination
$p_U(\nu)=\sum_g a_g p_U(g)$. The exterior metrics use
the Gram determinant of the corresponding vectors and
the tensor product has the product metric. Reordering
factors here means using the named permutation
isometry; it does not assert unrestricted commutation
of category multiplication.

Over a field $F\supseteq E$ a flag vector of shape
$\nu$ is a scalar multiple of the product of the
wedges of prefixes of **one** ordered basis of
$U\otimes F$. Let $V_\nu(F)$ be their linear span over
$F$. The Weyl lattice $L_\nu$ is the intersection of
$T_\nu(U)$ with $V_\nu(E)$ and inherits the metric.
An intersection of the integral lattice with a
field subspace is saturated. A complex flag vector
over a real place $v$ is unit when its pairing with
its conjugate under the complex bilinear extension
of the metric is one. It is called real if it lies
in the real place space. The complex conjugate in
the norm test matters even though the extension
itself is bilinear.

The empty shape gives the unit lattice $\mathcal O$.
For $m\omega_g$ the ambient factors are $m$ copies
of the $g$-th exterior power, and the flag tensors are
powers of decomposable wedges. For $g=\delta$ all
these powers span a line, so the Weyl lattice is the
rank-one full top wedge power repeated $m$ times.
The further representation-theoretic identifications
of Weyl spaces are context here, not new proofs of
irreducibility or of the coSchur correspondence.

## Lemma 15.11(a): the sum shape sits inside the tensor product

After reordering the ambient factors, a flag tensor
of shape $\nu+\nu'$ splits into two flag tensors of
the corresponding shapes, both made from the same
basis. A scalar multiple can be placed in either
factor. Consequently $V_{\nu+\nu'}(E)$ lies in the
tensor product of the two flag spans. Since the two
Weyl lattices are saturated over the ring of integers,
the quotient of each ambient lattice by its Weyl
lattice is torsion-free and projective. Both inclusions
therefore split. Their tensor product is then a
direct summand of the combined ambient tensor
lattice and equals its intersection with the tensor
product of the two field spans. It contains
$L_{\nu+\nu'}$, which remains saturated in it as
an intersection with the smaller field span. The metric
is the restriction because the factor reordering was
an isometry.

For a unit product flag at a real place, the norms
of its two nonzero factors have product one by the
tensor product metric. Rescale one factor by the
reciprocal of its norm and the other by the inverse
rescaling to make both unit while preserving their
tensor. The statement says every unit flag of the sum
shape has such a factorization; the cross tensor in
the example shows why arbitrary unit flags of the two
shapes need not combine to a flag.

## Lemma 15.11(b): an adapted pseudo-basis gives a saturated flag line

Let $W_g$ be a chain of saturated submodules,
of rank $g$ for each $g$ appearing among the columns.
Because the successive quotients are torsion-free over
the ring of integers, they are projective, and the
sequence splits. Splitting successively and extending
to $U$ gives a pseudo-basis
$U=\bigoplus_a\mathfrak a_a e_a$ with each $W_g$
the corresponding prefix. The top exterior power
$\bigwedge^g W_g$ is a rank-one direct summand in
$\bigwedge^g U$: in the exterior pseudo-basis it is
the prefix wedge with its product ideal coefficient.
Their tensor product is a rank-one direct summand
of $T_\nu(U)$, spanned over $E$ by the shared-basis
flag vector. It lies in $L_\nu$; if an integral
multiple of an element of $L_\nu$ lies in this
line, saturation in the ambient module already
forces the element to lie in the line. This proves
saturation within $L_\nu$.

The induced metric of each $\bigwedge^g W_g$ is
the determinant metric, so its degree is $\deg W_g$.
The rank-one tensor degree is the sum of factor
degrees ([XXXIV](degree-products-translation.md)).
Hence the flag line degree is $\sum_g a_g\deg W_g$.
For the rectangular shape $m\omega_g$ the result
is $m\deg W_g$. The saturated inclusions are about
integral lattices; the same calculation with an
arbitrary nonsaturated prefix is not a saturation
proof.

## What the category calculation does

For the fixed shape $(2,1)$, align the two row
supports to a common source port before subtraction.
The top row connects to both columns and the next
row only to the length-two column. Subtracting the
second support from the first identifies the
length-one column. The bottom nonempty row identifies
the length-two column. Evaluating these inferred
lengths against the prefix Gram determinants gives
the fixed flag line's squared norm. Without aligning
the source ports, the graph residual would not
compute the common column difference. This calculation
extracts the factor multiplicities rather than
assuming the list of lengths. It does not show that
a tensor is a shared-basis flag, and it does not
prove saturation or the determinant metric identity.

## Original Lean bodies

Printed Definition 15.10 and Lemma 15.11 (pp. 99–100).
In `proof/QL/P01/WeylLattice/Basic.lean`,
`piVec_wedge` is the column-prefix wedge tensor.
In `Products.lean`, `tensor_weylLattice`,
`isSat_weylLattice_add` and `exists_sat_weylLattice_add`
account for the factor isometry and saturated inclusion.
`IsFlagFor.exists_line`, `isSat`, `rk_flagLine` and
`deg_flagLine` treat the chain; `Metric.deg_wordMod`
uses the rank-one tensor degree after taking each top
wedge. The present common-basis product and
normalization are the printed argument. No use of
the resulting modules in an operational procedure is
translated here.

Local Lean proves that adjacent differences with a final zero row telescope to the first row length. It does not deduce nonnegativity or formalize the flag module.
