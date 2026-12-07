# LVI. Exact trace-form and degree comparisons

Work in the two-real-place field $E=\mathbb Q(\sqrt2)$,
with normalized trace (the mean of the two evaluations).
This is the source's case $N=2$, with $z$ a primitive eighth
root and $z+z^{-1}=\sqrt2$.
For a scalar $a=u+v\sqrt2$ and $x=s+t\sqrt2$,
write the form $a x^2$ in the rational coordinates $(s,t)$.
Taking the mean gives the rational Gram matrix

$$
\begin{pmatrix}u&2v\cr 2v&2u\end{pmatrix}.
$$

With $a=1+\sqrt2$ the trace of the coefficient alone is $1$,
but the form is not semidefinite: at the rational coordinate
vector $(2,-1)$ its value is $-2$. In contrast $a=2+\sqrt2$
has trace Gram leading minors $2,4$, both positive. The
trace of the whole bilinear form, not the trace of its array
of coefficients, is the useful construction.

For the degree comparison, take the free rank-two orthogonal
lattice over the ring of integers with field-valued Gram matrix
$\mathrm{diag}(2,2+\sqrt2)$. Write $W_1,W_2$ for the saturated
coordinate lines and $U$ for the lattice. With the source
definition $D(W)=\exp(-2N\deg W)$, here $N=2$, the three
values are $D(W_1)=4$, $D(W_2)=2$, and $D(U)=8$. The ideals in
the pseudo-bases are unit ideals, so these factors are norms of
the corresponding determinants. With $e^{2x}=2$ the inequality
$2\deg W_2-2\deg W_1\ge x$ becomes

$$
2^2 4^{-2} \le 2^{-2}.
$$

Both sides are $1/4$; the weak test passes and the strict test
does not. A sign error is visible by taking $x=0$: then the
degree statement is strict, and the correct rational test is
$1/4\lt 1$, not $1/4\gt 1$.

    >>> from lattice_filtration_equations.trace_degree import trace_comparison_witness, degree_comparison_witness
    >>> trace_comparison_witness()
    ((1, -2), -2, (2, 4))
    >>> ledger, comparisons, factorization = degree_comparison_witness()
    >>> tuple(map(int, ledger))
    (4, 2, 8, 4)
    >>> comparisons
    (False, True, True, False)
    >>> factorization
    (True, False)

## Lemma C.4(a): a single rational form detects definiteness at all real places

Let $E$ be the totally real field in the source, let $N=[E:\mathbb Q]$,
and let $F$ be a symmetric $r$-by-$r$ form over $E$. Use
the normalized field trace. On $E^r$, the associated rational
quadratic form is the mean of the place evaluations of
$F_v(x_v,x_v)$. If every $F_v$ is semidefinite, the mean is
nonnegative; if all are definite and $x\ne0$, its place
evaluations are strictly positive. For the converse in the
semidefinite case, the image of $E^r$ is dense in the direct
sum of the real place spaces. One way to see the density is to
extend a rational basis to the real place space by the
invertible embedding matrix, mapping the dense rational tuples
onto a dense set. Continuity extends nonnegativity to the
entire direct sum. Evaluating with only the $v$-coordinate
nonzero gives $F_v(y,y)/N\ge0$ for arbitrary $y$.

If the rational trace form is positive definite, it also
implies $F$ has no nonzero vector in its kernel: such a
vector would provide a nonzero trace-form vector of value
zero. Thus $\det F\ne0$, and each real embedding preserves
nonzero determinants. A real symmetric semidefinite form
with nonzero determinant is definite. This proves reflection
of definiteness as well as semidefiniteness. To compare $F$
and $G$ at every place use the semidefinite test for $G-F$.

The rational test in the printed proof first restricts a
symmetric form to a complement of its rational kernel. On
that complement, positive leading principal minors are
equivalent to positive definiteness by Sylvester's criterion.
The kernel contributes zero pairings, so this is also a test
of semidefiniteness of the original form. For definiteness,
require the kernel to be zero as well. In particular a zero
leading minor in the original coordinates does not refute
semidefiniteness: $\mathrm{diag}(0,1)$ is a simple control.
Rational trace, kernel bases, and the leading determinants
use exact linear algebra with polynomial bit complexity in
the source encoding. Clear input denominators and use
fraction-free elimination; intermediate determinants have
polynomial bit length by the usual determinant bound. This chapter illustrates the identities
and the tests; it does not benchmark or reproduce the full
encoding-time proof.

## Lemma C.4(c): turn degree sums into rational products

Given a pseudo-basis $W=\bigoplus_i\mathfrak b_i f_i$, use
the degree identity from 10.4 in the source's normalization:

$$
D(W)=\mathrm{Nm}\left(\prod_i\mathfrak b_i\right)^2
 \mathrm{Nm}\!\left(\det(h(f_i,f_j))\right).
$$

The rational norm factors are positive: ideal norms are
positive and all real Gram determinants are positive.
Thus powers with negative integer exponents are reciprocals
of nonzero rationals. For $q=\exp(2x)\gt 0$ we obtain

$$
\sum_i a_i\deg W_i\gt a_0 x
\quad\Longleftrightarrow\quad
\prod_i D(W_i)^{a_i}\lt q^{-N a_0}.
$$

Multiplication by the negative constant $-2N$ reverses the
inequality, while exponentiation preserves its new direction.
Replace $\gt $ and $\lt $ by $\ge$ and $\le$ to handle equality.
For the slope score, let $r=\mathrm{rk} U\gt 0$. Multiplying
by $r$ first turns $\deg W\gt \mu(U)+x$ into
$r\deg W-\deg U\gt rx$; the same argument compares
$D(W)^r/D(U)$ with $q^{-Nr}$. This is an exact decision on
rational inputs, not an approximation to either logarithm.
Use the known pseudo-basis computation for saturated submodules
(C.3), the determinant and norm computations, and the printed
bound $N\max\lbrace 2,r\rbrace^2$ on the absolute exponents.
A positive rational with $B$ bits has an integer power of
absolute exponent $m$ with at most $O(mB)$ bits, including
the reciprocal case. Thus the product and cross-multiplied
comparison have polynomial bit size in the stated encoding.
C.4(b)'s quantitative spectral bound is a distinct statement.

## Scope of the category calculation

In the two-line example a frozen graph for the tagged
orthogonal factors keeps the two determinant contributions
separate. Subtract the second summand's support from the full
support and evaluate the residual's norm factors. This
recovers the first summand's factor without recomputing a
determinant for the whole lattice. It is an exact deduction
of the surviving factors only because the orthogonal split
and pseudo-basis are already supplied. A general extension
with off-diagonal coupling needs the determinant or an
independent quotient certificate; graph residual alone does
not prove a factorization. For example, give the same diagonal
matrix an off-diagonal entry $1$ in both positions. The field
determinant becomes $3+2\sqrt2$, positive at both places, but
its norm is $1$, not the diagonal product $8$. The two diagonal
ledger factors are unchanged, so their support alone cannot
detect this failure. The ordinary rational product or
quotient is shorter in this example. The graph gives a
reusable, explicit record of which factors cancel.

## Source concordance and local scope

The printed lemma is on pp. 257–258 of [the pinned
paper](source-proof-index.md). The proofs of
`posSemidef_iff_trMat` and `totPos_iff_trMat` in
`proof/QL/P01/Data/Input/Checks.lean` use density and the
nonzero determinant, respectively. `totLe_iff_trMat`
reduces placewise order to the rational trace of the
difference. `proof/QL/LinAlg/Gram/Sylvester.lean` contains
`posSemidef_iff_det_lead` and `posDef_iff_det_lead_and_ker`,
which explain why the test is taken on a complement of the
kernel. The trace here is a normalized field trace, not
[LII](lattice-conventions-concordance.md)'s relative operator trace.

The proofs of `Metric.Over.exp_deg_eq`, `slope_test` and
`Metric.Over.compare_degrees` in
`proof/QL/P01/Data/Input/Degree.lean` establish the norm
identity and translate the strict and weak comparisons.
`exists_definiteness`, `feas_compareText` and
`plain_compareText` in `proof/QL/P01/Lemmas/Encodings.lean`
document the correctness and size obligations behind the
comparison. This connects the place weights and determinant
formula of [XLIII](hermitian-definition-concordance.md) to
the kind of exact order test used in [XLVI](module-lines-determinant-translation.md).
Here the comparison runs in the opposite direction because
of the negative degree exponent.

In local Lean, `SlopeProof.reversed_trichotomy_of_weak`
reuses the order-reflection result from XLVI to compose a
sign change with a supplied weak comparison in both
directions. This gives strictness in the reversed order and
equality without an approximation. It does not construct
the normalized trace, prove rationality of the expression,
or formalize the exponential function.

Run with `python -m lattice_filtration_equations.trace_degree`.

**Python example source:** [`trace_degree.py`](../src/lattice_filtration_equations/trace_degree.py)
