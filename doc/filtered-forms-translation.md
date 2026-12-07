# LXXIII. Joint orbit moments and filtered forms

Source: pinned PDF pp. 133–134 and only the data and conditions
of Definition 19.4, not the subsequent rounding operation.

For a compact group acting unitarily on irreducibles X and X′,
let A be equivariant from X tensor X to X′, p a unit vector
of X′, and σ its adjoint image. Decompose σ into singular
values sᵢ with orthonormal left and right vectors aᵢ,bᵢ.
Average the following Hermitian operators *as one tuple*:
the rank-one operator at γp, the s-weighted sum at γaᵢ,
and the s-weighted sum at γbᵢ. Each Haar mean commutes with
the group; irreducibility makes it scalar, and tracing
determines each scalar (1/dim X′ in the first slot and
trace-norm/dim X in each of the other two). Compactness places the mean in the
convex hull of that compact joint orbit. The ambient real
dimension is (dim X′)² + 2(dim X)², so Carathéodory gives
one joint quadrature with at most that dimension plus one
nodes. Independent choices of quadrature for the slots do
not justify using the same weights in the deduction.

Apply the first moment to A(y tensor y′), then the functional
u, and expand its inner products using equivariance of
the adjoint and the singular expansion. Bound each u(γp)
by the maximum at the selected nodes. Apply Cauchy–Schwarz
to the sum over both node and singular-vector indices,
with weights given by node coefficient times singular
value. The left and right squared sums are exactly given
by the second and third moments. This gives
(dim X′/dim X) times the trace norm of σ times the
finite maximum times the two input norms.

For Weyl terms, the squared scale of R equals the squared
Frobenius norm of σ since the output flag vector is unit.
The place-wise conclusion uses the complexified standard
unitary model in Remark 20.3, even for an estimate on real
inputs; it does not claim that all complex unitary flags
are real orthogonal flags. For each place the selected
γp are unit flag vectors in the source norming set, giving the comparison in 19.4(iii) with
the displayed trace factor. The dimension bound above is
at most four times the square of the larger dimension.

Extract only these conditions from 19.4:
1. The form space is the direct sum of the images of iota;
   absence of all coefficients at and below α defines
   the strictly later subspace.
2. On input from the algebraic dual lattice, theta is integral
   and differs from twice iota by a strictly later form.
3. For each place the iota norm is controlled by one finite
   set of norming vectors and the specified coefficient.

Verify (1) by the orthogonal Weyl decomposition and
bijectivity of each R on its own block: every form restricts
to its component, and vanishing on the earlier direct sum
is exactly vanishing of the earlier coefficients. A
saturated earlier lattice term is a direct summand, so
choose an O-linear retraction onto it. R coincides there
with the integral elementary map. Consequently the dual
functional composed with R and the retraction is integral
on the entire lattice. Doubling agrees with twice iota on
the earlier term, proving (2) and injectivity via the
diagonal component. For symmetric forms restrict to the
even-sign components and instead sum the unsymmetrized
map with its transposed map; exchange preserves the blocks
and fixes the form on the earlier term, giving the same
twice-iota condition. The retraction need not commute with
exchange. (3) is the joint moment estimate. The lattice
and subquotient properties are not proved by the norm
estimate.

## Exact controls

The first computation is a two-node diagonal moment fixture,
not a new irreducible representation. All three target
moments hold with a common distribution; skewing the two
weights leaves the same positive support but breaks the
last two moment equations.

    >>> from fractions import Fraction
    >>> from lattice_filtration_equations.filtered_forms import joint_diagonal_moments, integral_extension
    >>> joint_diagonal_moments()
    ((1,), (Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 2), Fraction(1, 2)))
    >>> joint_diagonal_moments(Fraction(3, 4))[1:]
    ((Fraction(3, 4), Fraction(1, 4)), (Fraction(1, 4), Fraction(3, 4)))

The second fixture retracts onto the first tensor coordinate,
but uses the second coordinate as a correction. That
retraction does not commute with exchange. Symmetrizing the
induced form gives the doubled earlier coefficient and is
invariant under exchange despite the choice of retraction.

    >>> integral_extension((2, 1, 3, 0)), integral_extension((2, 3, 1, 0))
    (8, 8)
    >>> integral_extension((2, 0, 0, 0)), integral_extension((0, 1, 0, 0))
    (4, 1)
    >>> integral_extension((2, 1, 3, 0), symmetrize=False)
    3

Lean isolates exchange and doubling of the integer retraction slice.
Run `python -m lattice_filtration_equations.filtered_forms`.

**Python example source:** [`filtered_forms.py`](../src/lattice_filtration_equations/filtered_forms.py)
