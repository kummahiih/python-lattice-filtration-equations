# LXIX. Semistandard pseudo-bases and the Pieri norm

Source: Definitions 20.9, 20.11 and Lemmas 20.10, 20.12–20.13,
pinned PDF pp. 124–126. This uses the highest weight bound (20.1)
and dimension formula (20.2), the isotypic decomposition in
20.2, and the character count and Pieri rule in 20.8. Those
representation-theoretic inputs are not consequences of the
finite checks below.

## Row multisets give an integral triangular basis

For a semistandard tableau $Q$, let $b_Q$ sum the signed
exterior tensors of the distinct tableaux obtained by permuting
entries in each row. Repeats in a row do not multiply a term.
A repeated entry in a column annihilates it; sorting a column
otherwise contributes the permutation sign.

Apply an indeterminate matrix to the highest tensor. A monomial
in the entries of this matrix records, for each row and each
letter, how often that letter occurs in that row. Thus its
coefficient is exactly $b_Q$. The polynomial has image in the
Weyl subspace: applying any linear functional that annihilates
that subspace gives a polynomial which vanishes on rational
invertible matrices, and therefore vanishes identically.
All the tensors in this coefficient have the same weight.

In each row, each rightmost prefix of columns takes the largest
available entries when the row is in semistandard order.
Consequently the weighted prefix of any permutation dominates
that of $Q$ after summing rows. A nonzero tensor, sorted in
columns, has the same prefix weights as before sorting. Equality
of all the prefixes forces equality of the row multisets in
each prefix: every row contribution to each dominance difference
is nonnegative. Taking consecutive prefix differences forces
each box entry to be unchanged. The coefficient at $e_Q$ is
therefore one, and all other tensors are strictly higher in the
partial order. Use the fixed total refinement of 20.7.

In a fixed weight the coordinates at semistandard tensors of
the $b_Q$ are a unitriangular matrix of integers. Their number
equals the weight dimension by 20.8, so they are a basis and
these coordinates determine any vector. For an input pseudo-basis
the coefficient ideal of an exterior tensor depends only on
weight, so changing coordinates by the matrix or its integral
inverse preserves the common ideal. Necessity follows from the
ambient tensor pseudo-basis; sufficiency follows from the
integrality of all the signed coordinates. This proves the
assertion for the intersection lattice, not just for its span.

The category-equation selector removes zero wedges while
retaining individual row occurrences. The signs remain exact
arithmetic outside the selector; an unsigned support comparison
cannot prove the triangular coefficient claims.

    >>> from lattice_filtration_equations.semistandard_basis import exact_example, row_basis_example
    >>> positive, negative, repeated = exact_example()
    >>> positive[(1, (2, 3))], negative[(1, (2, 3))]
    (1, -1)
    >>> repeated
    {(1, (1, 2)): 1}
    >>> row_basis_example((1, 2), 2)
    {(2, (1, 2)): 1}

## Normalize the elementary map by its highest tensor

Let $S$ be a vertical strip of eligible row indices, so
$\mu'=\mu+\epsilon_S$ is a shape. In a column of original
height $h_i$, let $s_i$ be the number of additions. The elementary
Pieri map comultiplies the strip wedge across slots of sizes
$s_i$, then wedges each slot onto its old column. Its
evaluation on $p_\mu\otimes e_S$ is a signed sum over these
partitions of $S$. A surviving term has weight $\mu'$ in the
target tensor and must be its distinguished highest tensor, up
to sign, by (20.1). Only the partition assigning indices
$h_i+1$ through $h_i+s_i$ to column $i$ can do this. Fix the
overall sign to send the source tensor to $p_{\mu'}$. Orthogonal
projection of the target and restriction of the source give
the equivariant map $W_{\mu,S}$ with this same normalization.

Write $d_{ab}(\mu)=\mu_a-\mu_b+b-a$. The squared scale is
the product of $d_{ab}(\mu)/(d_{ab}(\mu)-1)$ over $a\lt b$ with
$a$ outside $S$ and $b$ in $S$. The strip condition gives
$\mu_a\gt \mu_b$ for all those crossing pairs and ensures
all displayed denominators are positive. Denote the product by
$\Pi_S(\mu)$.

Here is the norm computation. The multiplicity-one isometric
inclusion $\Phi$ of the target has adjoint proportional to $W$.
For the unit highest vector $\widehat w=\Phi(p_{\mu'})$,
normalization says that the squared overlap $\kappa(\mu,S)$
of $\widehat w$ with $p_\mu\otimes e_S$ is the reciprocal of
the squared scale. Compute the overlap by induction on the
largest selected index, starting at an empty strip:

1. Truncate the alphabet to that largest index. Exterior
   multiplication by the fixed remaining flag letters is an
   isometry from the truncated highest-weight orbit onto the
   corresponding suborbit in the full alphabet. Raising
   operators with upper index outside the truncation annihilate
   the strip wedge. They also annihilate the suborbit: such a
   move would increase one of the prefix sums which already
   equals the highest weight prefix, contradicting (20.1).
   The truncated unit highest vector is therefore the full
   one up to sign, and the product has no crossing pairs
   beyond this alphabet.
2. Now the largest index belongs to the strip. Take the
   complement in this truncated alphabet. Compose the isometric
   inclusion with exterior multiplication against the complement
   wedge, giving a map from the shifted Weyl module tensored
   with the complement wedge into the old Weyl module tensored
   with the determinant. Its composite with its adjoint is
   scalar on that latter module. In the exterior orthonormal
   basis, its trace is the sum of the squared norms of the
   components of the inclusion, hence the shifted Weyl dimension.
   Dividing by the old Weyl dimension gives the scalar
   $N_{\mu'}/N_\mu$. Its adjoint on the determinant-twisted
   highest tensor has this squared norm and overlap with
   $p_{\mu'}\otimes e_{S^c}$ equal up to sign to the original
   overlap. Thus
   $\kappa(\mu,S)=\kappa(\mu',S^c) N_{\mu'}/N_\mu$.
3. The complement has smaller largest index, and its addition
   yields a determinant shift, which is a shape. In the dimension
   ratio the factors with $a$ in $S$ and $b$ outside $S$ are
   $(d_{ab}+1)/d_{ab}$; they cancel the complement-overlap
   factors. The factors with $a$ outside $S$ and $b$ in $S$
   are $(d_{ab}-1)/d_{ab}$; all others are one. This proves
   $\kappa=1/\Pi_S(\mu)$.

In the two-dimensional wedge control the first missing row
precedes the selected lower row and the squared scale is two,
agreeing with the normalized alternating block of LXVIII.
The opposite crossing orientation would try to divide by zero
even for the valid strip selecting the first row at zero shape.

    >>> from lattice_filtration_equations.pieri_norms import pieri_factor, pieri_product
    >>> pieri_factor((0, 0), (1,)), pieri_factor((1, 0), (2,))
    (Fraction(1, 1), Fraction(2, 1))

## Telescope in the tableau order

Put $d_a(\mu)$ equal to the product of $d_{ab}(\mu)$ over
$b\gt a$, and $\Psi_S(\mu)$ equal to the product of $d_a(\mu)$
over $a$ outside $S$. Then
$\Pi_S(\mu)=\Psi_S(\mu)/\Psi_S(\mu+\epsilon_S)$.
The $d_a$ decrease with $a$ and are at least one.
For columns in right-to-left tableau order, the next column
has at least as many entries in every initial segment. Its
complement is shorter or equal and lies no earlier
componentwise; its $\Psi$ is at most that for the previous
column at the same shape. Multiplying the ratios leaves
the first numerator and the last denominator, with all
intermediate transition ratios at most one. The last denominator
is at least one and the first numerator is at most $d(\nu)$,
the product of all pair factors at the initial shape. Here
$d(\nu)$ is not the Weyl dimension $N_\nu$.

For a strip crossing, the logarithm of its factor is at most
$1/(d_{ab}-1)$, hence at most $1/(b-a)$. Summing first at
fixed selected row or first at fixed unselected row gives
the smaller of their counts times $1+\ln\delta$, by the
harmonic bound. Summing this over the strips gives the
second assertion of 20.13. No floating-point comparisons
are used as proof certificates.

    >>> pieri_product((2, 1, 0), ((3,), (2, 3)))
    (Fraction(8, 1), 16)
    >>> pieri_product((2, 1, 0), ((2, 3), (3,)))  # same columns, wrong order
    Traceback (most recent call last):
    ...
    ValueError: Expected weak row order and nondecreasing column lengths

The local Lean slice checks one step of membership in a shared
principal integer ideal under a triangular coordinate change.
It does not prove the representation-theory inputs or the general
Dedekind-module statement. Run `python -m lattice_filtration_equations.pieri_norms`
and `python -m lattice_filtration_equations.semistandard_basis`.

**Python example sources:** [`pieri_norms.py`](../src/lattice_filtration_equations/pieri_norms.py) · [`semistandard_basis.py`](../src/lattice_filtration_equations/semistandard_basis.py)
