# LXXV. Weighted flags and their optimum

Source: Definitions 25.7–25.8, Lemma 25.9, Definition 25.10
and Lemma 25.11 (pinned PDF pp. 162–164).

## The two filtrations behind the formulas

A weighted flag is an increasing strict chain of subspaces,
with strictly decreasing numbers on successive blocks.
Its plus-vector repeats a block number by the block rank.
Compatible basis coordinates are not generally in plus-vector
order. For two flags use the common bifiltration quotients:
at (k,j) take the intersection of the flags modulo the sum
of its two preceding intersections. Representatives of
bases of these quotients span all intersections by induction
on (k,j). In particular they span the full space. The
dimensions of the quotients telescope, since the two
preceding subspaces intersect at the previous diagonal
intersection; their sum is the original space dimension.
Thus the representatives are one common compatible basis.
The intersection-dimension definition of the flag pairing
is precisely the coordinate dot product in this basis.

For a nonzero tensor, the Hilbert–Mumford value is the
*least* weight of a nonzero term in a compatible basis,
with the opposite sign from one common convention.
At a threshold, tensors of value at least that threshold
and the zero tensor form a subspace: it is spanned by the
exterior products of vectors from flag terms whose declared
entry weights sum to at least that threshold. To see equality,
expand such vectors in a compatible basis: each actual
coordinate has weight at least the declared term's number.
In the other direction each basis wedge tensor with
sufficient weight already belongs to that span. Hence no
choice of compatible basis changes the value. Tensor products
of the exterior factors obey the same proof, and a direct
sum takes the minimum over nonzero summands.

An equivariant map cannot create a lower weight, since it
commutes with the torus. The lowest nonzero summands in a
tensor product form an actual tensor product of its factors'
lowest summands; this product is nonzero over a field, so
values add. This noncancellation argument uses the grading,
not addition of an unsigned set of occurrences.

For any given column size, the largest possible sum of
basis weights is the sum of that many largest coordinates.
It is unique at a block break, where there is a strict gap
to the next block (and trivial uniqueness at full size).
Summing over columns gives 25.9(b) and shows that equality
at allowed column lengths forces the single top flag line.
If a shape equals a positive multiple of the plus-vector,
its nonzero column lengths are block breaks. In a common
basis its flag tensor has weight vector equal to that same
multiple of the flag's coordinate vector, because the number
of columns meeting each row equals the row weight. This
gives the mixed flag pairing in 25.9(c). For a diagonal
one-parameter subgroup the summands are powers of the
parameter: the whole vector tends to zero exactly when its
least present exponent is strictly positive, not zero.

## Least-norm certificates in a fixed basis and global uniqueness

Fix a compatible basis and take the point of least Euclidean
norm in the convex hull of present weights. It has nonnegative
coordinates summing to the tensor's positive total size.
It lies in the relative interior of its minimal face; the
directional derivative in both tangent directions vanishes.
It is thus the perpendicular projection of zero onto the
rational affine span of that face, so it is rational. The
first derivative toward any convex hull point gives its
supporting inequality. Its dot product with at least one
present weight equals its squared norm because it is a
convex combination of those weights. At any test direction the
least dot product is bounded by the dot product at this point,
then by the product of norms.

Every basis gives a subset of a common finite list of
possible exterior weights, so only finitely many norms of
least-norm points can occur. Choose a basis where this norm
is largest, not smallest, and let the resulting coordinates
define a flag ξ. Then w(y,ξ)=||ξ||², and every test flag has
w(y,ρ) at most ||ξ|| times ||ρ||. To get the stronger mixed
pairing, use a common basis for ξ and ρ and perturb ξ by
ε times the coordinates of ρ. The minimum of linear
forms is superadditive, so it gives a lower bound
||ξ||²+εw(y,ρ). The global product-of-norm bound, followed
by twice-the-product at most sum of squares, gives the
upper bound ||ξ||²+ε⟨ξ,ρ⟩+ε²||ρ||²/2. Divide by positive
ε and take it to zero. This proves the mixed supporting
inequality, which is not the fixed-basis projection alone.

If both flags are optimal then both squared norms are at
most their common pairing. In a common compatible basis
their squared coordinate difference is therefore at most
zero. Equality of those coordinates identifies the flags,
not only their sorted spectra.

## Exact controls

The fixed-basis example verifies both convex membership
and supporting inequalities. The uniformly weighted mean
of the very same support is not the least-norm point.
As a separate check, flags of equal sorted spectra can
have smaller mixed pairing than their common squared
norm, and a zero exponent does not give decay.

    >>> from fractions import Fraction as Q
    >>> from lattice_filtration_equations.weighted_flag_certificate import convex_support_certificate, common_basis_pairing, tends_to_zero
    >>> support = ((4, 0, 0), (1, 3, 0), (1, 2, 1))
    >>> x, norm2, pairings, accepted = convex_support_certificate(support, (Q(1, 7), 0, Q(6, 7)))
    >>> x, norm2, pairings, accepted
    ((Fraction(10, 7), Fraction(12, 7), Fraction(6, 7)), Fraction(40, 7), (Fraction(40, 7), Fraction(46, 7), Fraction(40, 7)), True)
    >>> convex_support_certificate(support, (Q(1, 3),) * 3)[-1]
    False
    >>> common_basis_pairing((2, 1), (1, 2)), common_basis_pairing((2, 1), (2, 1))
    (4, 5)
    >>> tends_to_zero(((1, 0), (0, 1)), (1, 0))
    False

Lean checks the last arithmetic implication of optimality:
if $(a-b)^2$ is nonpositive then the integer coordinates
$a,b$ coincide. The [later fixed-basis Lean model](../lean/WeightedFlagCertificate.lean)
extends this to finite dot-product distributivity, convex membership
with a positive integer denominator, the supporting norm inequality
and uniqueness on the enumerated coordinates. Neither model proves
the global existence or perturbation argument.

Run `python -m lattice_filtration_equations.weighted_flag_certificate`.

**Python example source:** [`weighted_flag_certificate.py`](../src/lattice_filtration_equations/weighted_flag_certificate.py)
