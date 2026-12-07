# LVIII. A short Hermite basis and the quotient it frames

Start with the three-coordinate integer lattice and the
two rows $u=(2,0,1)$, $v=(0,1,1)$. Their first two columns
are pivots and the maximal minors in column order are
$2,2,-1$. The sum of their squares is $9$: this is the
squared covolume of the row lattice in the coordinate
Euclidean metric. The unit minor on columns two and three
also provides a simple primitive completion: adjoining
$e_1$ gives a unimodular basis.

Change the ambient Gram form to
$Q=\mathrm{diag}(1/4,2,3)$. The same rows then have Gram
matrix

$$
TQT^T=\begin{pmatrix}4&3\cr3&5\end{pmatrix},
$$

so their squared covolume is now $11$. A lower bound of
$1/4$ on the ambient eigenvalues gives the comparison
$(1/4)^2\cdot9\le11$. This direction matters: a lower
metric bound turns a given *upper* metric covolume bound
into an upper bound on the ordinary coordinate
covolume.

In the unimodular frame $(u,v,e_1)$ the orthogonal quotient
is represented by the projection of $e_1$ and has squared
length $3/22$; the ambient dual has Gram matrix
$\mathrm{diag}(4,1/2,1/3)$ in the metric-dual basis.
As a negative control, the rows $(2,0,0)$ and $(0,1,0)$
still span a two-dimensional real plane but fail to extend
to an integral basis: $e_1$ gives nonzero torsion of order
two in the quotient group. Having a real orthogonal
complement does not certify primitivity.

    >>> from lattice_filtration_equations.hermite_size import hermite_size_witness, hermite_negative_controls
    >>> volumes, quotient, verified = hermite_size_witness()
    >>> volumes[0], tuple(map(int, volumes[1:]))
    ((2, 2, -1), (9, 11))
    >>> quotient[0], str(quotient[1]), tuple(map(str, quotient[2]))
    (('input:2',), '3/22', ('4', '1/2', '1/3'))
    >>> verified
    (True, True, True)
    >>> d_sq, too_large, index, order_two = hermite_negative_controls()
    >>> int(d_sq), too_large, int(index), order_two
    (1, True, 2, True)

The checks verify the minor sum, the metric comparison,
and the quotient certificate. In the first negative control
the volume is unchanged but the non-Hermite coefficient is
too large. In the second the displayed full-rank frame has
index two and twice the first coordinate vector already
lies in the specified rank-two subgroup.

## C.1(a): bound the coefficients of a supplied Hermite basis

For a rank-$g$ row basis $T$ in Hermite normal form in
$\mathbb Z^r$, let $d$ denote its covolume under the
coordinate Euclidean metric. For $g=0$ there are no
entries, so assume $g\ge1$. By Cauchy–Binet,
$d^2=\det(TT^T)$ is the sum of squares of all maximal
minors, so each such minor has absolute value at most
$d$. Take the square submatrix of pivot columns.
Its determinant $\Delta_0$ is the product of its positive
integer pivots, so $\Delta_0\ge1$ and each pivot is at
most $\Delta_0\le d$. The Hermite pivot-column rule bounds
every entry in a pivot column by its pivot in absolute
value.

Write any other column as a linear combination of the
pivot columns. Cramer's rule gives coefficients that are
maximal minors divided by $\Delta_0$, each of absolute
value at most $d$. In each row the resulting sum has at
most $g$ summands of magnitude at most $d^2$. Therefore
each entry has absolute value at most $g d^2$. The same
bound covers pivot columns since $g,d\ge1$. The HNF
hypothesis matters: arbitrary unimodular row changes can
make entries large while keeping the Gram determinant.
For example a shear of the standard two-row basis by
adding three times one row to the other has $d=1$ but
an entry $3\gt 2d^2$.

## C.1(c): why the basis has few bits, and what its frame computes

Suppose $X$ has rational Gram $Q$ and $W$ has given HNF
basis $T$ in the coordinates of $X$. By C.1(b) as treated
in [LVII](spectral-transport-translation.md), pick a
positive spectral floor $\tau\ge2^{-p(\beta)}$, with
$\beta$ the encoded size of $Q$. For any row combination
of $T$, the ambient comparison gives a comparison of
restricted forms $TQT^T\ge\tau TT^T$. Both restricted
forms are positive definite when the rows are independent
and $g\gt 0$. Conjugate the first by the inverse square root
of the second *unscaled* form $TT^T$ to obtain eigenvalues
at least $\tau$. Taking their product proves

$$
\det(TQT^T)\ge\tau^g\det(TT^T).
$$

If the metric covolume is at most $2^G$, the coordinate
squared covolume is at most $2^{2G}\tau^{-g}$.
C.1(a) bounds every HNF entry by $g$ times this number,
so the bit length of the entire basis is polynomial in
$\beta$ and $G$ (the ambient dimension is part of the
explicit input). This size estimate itself does not use
primitivity. In rank zero, the basis is empty and the
determinant convention is one.

For the Gram identities in the second part take $W$
primitive; complete its basis to a unimodular frame and
write the ambient Gram in that frame as

$$
\begin{pmatrix}A&B\cr B^T&C\end{pmatrix}.
$$

Then the Gram of $W$ is $A$, and the Gram of the
orthogonal quotient on the complementary generators is
$C-B^T A^{-1}B$. Indeed the projection onto $W$ has
coefficient matrix $A^{-1}B$ on those generators.
Removing that component leaves exactly the stated Gram.
For the ambient dual the Gram is $Q^{-1}$ in the
metric-dual frame. The alternative used by the original Lean
forms the embedded dual lattice $X^\sharp\cap W^\perp$
and dualizes inside $W^\perp$, giving the same quotient
metric in its resulting basis. The quotient-dual argument
in [XXXIII](slope-duality-translation.md) explains the
same mechanism for degree duality.

If $X$ has the module action and $W$ is invariant,
the restricted action has integer coordinates in the
basis of $W$; the induced action is the lower diagonal
block on the quotient frame. The dual action of an
isometry is represented in the corresponding dual basis
by the inverse transpose. These frame changes, rational
matrix operations and the underlying Hermite completion
have polynomial bit complexity in the stated encoding.
The chapter illustrates their identities for a supplied
frame rather than implementing a general algorithm.

## Graph deduction and its boundary

Freeze three connector stars in the ordered frame
$(u,v,e_1)$. Subtract the first two stars from the full
support to deduce which coordinate survives. In a
certified unimodular frame it labels the quotient generator.
This operation preserves its channel exactly; it cannot
certify primitivity or calculate the Schur complement.
In the torsion control the very same three graph tags can
be retained, but the corresponding integer frame has
determinant two. The label of a surviving real direction
does not determine the quotient group. Choosing the final
coordinate directly is simpler in this fixed frame;
the category expression makes the support residual
explicit when composed with other typed operations.

## Original Lean bodies

Printed C.1(a,c), p. 256. In
`proof/QL/LinAlg/Hermite/Entries.lean`,
`abs_minor_le` and `IsHNFWith.eq_sum_minor_div`
give the minor bound and Cramer's formula.
`IsHNF.abs_cast_le` combines them with the positive pivot
determinant, and `IsHNF.abs_apply_le` states the integer
entry bound. In `proof/QL/Algo/Lattice/Given/Sizes.lean`,
`pow_mul_covol_sq_le` pulls the spectral comparison back
through the basis and uses determinant monotonicity;
`abs_hnfOf_le_of_covol` composes with the coordinate bound.
`proof/QL/P01/Data/Input/Euclid.lean`,
`sizes_hnf`, `Realizes.quot`, `Poly.given_dual` and
`Poly.given_parts` address the encoding size and forms.
`exists_sublattices` in `proof/QL/P01/Lemmas/Encodings.lean`
assembles the computation and its semantics. The explicit
Schur-complement explanation is a companion derivation,
not a claim that the original Lean uses that frame construction.

The local theorem `SlopeProof.sum_symmetric_intervals`
combines supplied signed bounds on the Cramer summands,
without proving those bounds from matrices. The basis and
quotient computations in this chapter are exact Python
examples, not a local Lean formalization of Hermite normal form.

Run with `python -m lattice_filtration_equations.hermite_size`.

**Python example source:** [`hermite_size.py`](../src/lattice_filtration_equations/hermite_size.py)
