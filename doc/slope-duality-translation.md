# XXXIII. Dual lattices, annihilators, and slope reversal

This chapter translates the Duality clause of Lemma 10.5 and follows its
use in Corollary 10.8(c). Source: [Paper 1, November 2026, printed pp. 55–58](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf).
The [proof index](source-proof-index.md) distinguishes the original
formalization from the local exact Euclidean examples and conditional Lean.

## Worked example: why the quotient metric matters

Let $M=\mathbb Z^2$ with Gram entries $G_{11}=4$, $G_{12}=G_{21}=2$,
$G_{22}=3$. Take the primitive first coordinate $W$ and $Q=M/W$.
The squared norm of the quotient generator is $3-2^2/4=2$. In the dual
coordinate basis the Gram has entries $(3/8,-1/4;-1/4,1/2)$. The
annihilator of $W$ is the second dual coordinate, of squared norm $1/2$.
The quotient of the dual by that annihilator must be projected: its
squared norm is $3/8-(-1/4)^2/(1/2)=1/4$, not $3/8$.

    >>> from lattice_filtration_equations.slope_duality import worked_example
    >>> c = worked_example()
    >>> c.quotient_gram, c.annihilator_gram
    (((Fraction(2, 1),),), ((Fraction(1, 2),),))
    >>> c.dual_quotient_gram, c.sublattice_dual_gram
    (((Fraction(1, 4),),), ((Fraction(1, 4),),))

On primal coordinates the algebraic transpose of the quotient matrix
is **not** its metric adjoint. The former takes dual quotient
covectors into dual ambient covectors; the latter lifts primal quotient
vectors orthogonally into the primal ambient space.

    >>> c.quotient_transpose, c.quotient_adjoint
    (((Fraction(0, 1),), (Fraction(1, 1),)), ((Fraction(-1, 2),), (Fraction(1, 1),)))

## Duality over a ring of integers

Fix a Hermitian lattice $M$ over the ring of integers $\mathcal O$ of
a number field $E$. Use the algebraic dual $M^\vee=\mathrm{Hom}_{\mathcal O}(M,\mathcal O)$
with its induced metric at each Archimedean place. If $W$ is saturated,
the clause asserts that its annihilator $W^\perp$ in $M^\vee$ is
isometric to $(M/W)^\vee$, that $M^\vee/W^\perp$ is isometric to $W^\vee$,
and that annihilators are a bijection reversing inclusion. It also
asserts $\mu(M^\vee)=-\mu(M)$ for positive rank and
$\mu_{\max}(M^\vee)=-\mu_{\min}(M)$ with the zero-rank conventions.

**Degree.** If the pseudo-basis of $M$ uses vectors $e_i$ and fractional
ideals $\mathfrak a_i$, the dual uses its algebraic dual basis and ideals
$\mathfrak a_i^{-1}$. At a real place the Gram of that basis is the inverse
of the original; at a complex place in the source convention it is the
inverse of the conjugate. Its determinant is reciprocal in both cases,
because a positive-definite Hermitian Gram has positive real determinant.
The logarithms of the ideal norms also negate. Substitution in (10.2)
gives $\deg M^\vee=-\deg M$; equal positive rank gives the slope formula.
The degree identity includes rank zero by degree zero.

**Modules and metrics.** With $Q=M/W$, the exact sequence of modules
splits because $Q$ is projective, not because there is an integral
orthogonal lift. Its dual starts with $q^\vee:Q^\vee\to M^\vee$ whose
image is exactly the functionals vanishing on $W$. Its restriction map
$i^\vee:M^\vee\to W^\vee$ is onto, and has this same kernel. The latter
kernel is saturated since $W^\vee$ is torsion-free. At each place the
orthogonal splitting $M_v=W_v\oplus W_v^{\perp_h}$ is isometric with
$Q_v$ represented by the second summand. In the corresponding dual
orthogonal splitting, $q^\vee$ is the inclusion of that summand and
$i^\vee$ the projection onto the first. These fiberwise identifications
prove both asserted isometries, including the quotient metric for the
second one.

For a real adapted Gram $G$ with first block $A$, off-diagonal block $B$
and lower block $D$, put $S=D-B^TA^{-1}B$. Block elimination gives the
factorization of $G$ into a lower unit triangular factor, the block
diagonal form with entries $A,S$, and the transpose upper factor. Invert
these factors in reverse order. Then the lower-right block of $G^{-1}$
is $S^{-1}$ and its cross block is $-A^{-1}BS^{-1}$. The Schur complement
of $S^{-1}$ in $G^{-1}$ is $A^{-1}$, since this eliminates the
$A^{-1}BS^{-1}B^TA^{-1}$ correction to the upper-left block. The two
Gram calculations correspond exactly to the two isometries above.

**Order and extrema.** The evaluation bidual of a finite projective
module is itself. Over $E$, taking the annihilator twice recovers the
original span, and saturation means recovering the module by
intersecting with that span. Consequently the double annihilator
recovers every saturated $W$, and conversely every saturated submodule
of $M^\vee$ is reached. Inclusion reverses since a functional
annihilating the larger submodule annihilates the smaller one. The
nonzero sublattices of $M^\vee$ used in the maximum slope therefore
correspond to the nonzero quotients of $M$ used in its minimum slope;
the corresponding slopes differ by a sign. Negating the minimum
gives the maximum, and the zero lattice
has $-\infty$ as maximal slope and $+\infty$ as minimal slope.
Applying this identity to the bidual also yields
$\mu_{\min}(M^\vee)=-\mu_{\max}(M)$.

The [upstream degree and order proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Duality.lean#L23-L86)
uses the inverse transpose of the Gram, the quotient-matrix description
of the annihilator, and the degree order isomorphism; the
[dual quotient geometry](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Filtration/Dual.lean#L20-L95)
proves both isometries and the relative subquotient version.
These are original number-field proofs, not local Lean results.

## Reversing the category equation

The frozen primal triangle is `O*((C(W)*(C(M)+I))*C(Q))*O`.
Expand it into the two side arrows and the direct shortcut. The
dual triangle `O*((C(Qd)*(C(Md)+I))*C(Wd))*O` has the same
three arrows after label dualization and reversing each endpoint pair.
This is checked from explicit frozen edges, not by an unrestricted
anti-automorphism law for open expressions. On typed maps, the
independently verified calculation is

$$
(q\circ i)^\vee=i^\vee\circ q^\vee=0.
$$

The zero is an integral zero matrix and still labels a shortcut on
the graph. It is not the literal `O`. Neither the frozen equality nor
the transpose formula proves metric isometry; the two exact Gram
comparisons do that. The opposite graph makes path reversal easy
to inspect, but the algebra by itself supplies neither perfection of
the pairing nor contractivity of any mislabeled primal map.

Finally let $0=M_0\subsetneq\cdots\subsetneq M_s=M$ be the canonical
filtration of a nonzero lattice. For $A\subseteq B$ among its terms,
$A^\perp/B^\perp$ inside the dual identifies isometrically with
$(B/A)^\vee$: view $A^\perp$ as $(M/A)^\vee$ and apply the quotient
isometry above to $B/A\subseteq M/A$. Semistability is preserved
because a semistable positive-rank lattice has both extrema equal
to its slope. Reverse the order of the chain and negate the quotient
slopes, so the slopes are again strictly decreasing. The uniqueness
in Corollary 10.8 identifies this reversed annihilator chain with
the canonical filtration of the dual. This is the dependency of
10.8(c) on Duality, not a second proof of the existence of the
canonical chain.

Local Lean covers pointwise annihilator antitonicity and negation of
an attained integer minimum; it does not prove perfect pairings,
dual metrics, or semistability. The exact Python checker covers the
two Gram equalities and typed triangles with a supplied adapted basis.
Run `python -m lattice_filtration_equations.slope_duality`.

Next: finish the non-algorithmic parts of Lemma 10.5. Scaling and
tensor/exterior powers have explicit determinant calculations.
Finiteness should remain a separately tracked cited dependency until
its proof has been read and translated.

**Python example source:** [`slope_duality.py`](../src/lattice_filtration_equations/slope_duality.py)
