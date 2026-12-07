# Worked examples IX: exact parametric families

We now derive a sufficient (and for the specified strict flag necessary)
parameter region, before substituting numerical values. The slope
convention is unchanged. The coefficient Gram is $K\otimes H$, with
$`H=\begin{pmatrix}2&1\cr 1&2\end{pmatrix}`$. For integers m,n not both zero,
$m^2+mn+n^2$ is a positive integer (complete the square), hence the
shortest squared norm of H is 2. Its determinant is 3; $2^2\ge3$.
Consequently every positive multiple dH is semistable by the
rank-two criterion. Its squared covolume is $3d^2$, so the slopes of
such blocks are ordered exactly as their positive scalars d.

We use SymPy 1.14.0 for exact rational-function normalization and
matrix algebra, not general inequality solving. The symbolic
identities are checked by canceling rational functions to zero;
their denominators must be nonzero on the explicit domain.
Specialization accepts only integers and fractions, rejecting floats.
The existing independent exact flag certificate checks all projected
Gram matrices and their semistability. This is not a general symbolic
e-graph or a general canonical filtration algorithm.

## 43. Two equal components, either sign

Write $a\gt 0,\quad 0\le t\lt a,\quad b=st$ with $s=\pm1$. Thus $t=|b|$.
The coordinate blocks are aH. The mixed first generator is
$(1,-s)$, with complement $(0,1)$; the determinant of this basis is 1.
The pullback expansion is $aH+aH-2tH=2(a-t)H$.

In the adapted component basis the scalar matrix is

$$
\begin{pmatrix}2(a-t)&-s(a-t)\cr -s(a-t)&a\end{pmatrix}
$$

and its scalar Schur complement is

$$
a-\frac{(a-t)^2}{2(a-t)}=\frac{a+t}{2}.
$$

For any scalar block matrix tensored with H, the Schur complement
is the scalar Schur complement tensored with H, since
$(dH)^{-1}=d^{-1}H^{-1}$. Both pivots are positive on the domain,
which also proves positivity of the original Gram by congruence.
Saturation follows from the unimodular basis tensored with $`I_2`$.

The strict inequality $2(a-t)\lt (a+t)/2$ is equivalent to $3a\lt 5t$.
Thus the mixed rank-two stage is canonical exactly when $t\gt 3a/5$
(for this proposed full two-stage flag). The opposite sign
changes the actual sublattice, not the inequality.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.parametric import equal_components
    >>> family=equal_components()
    >>> family.verify_identities()
    True
    >>> family.diagonal_terms, family.cross_terms
    ((a, a), (-2*t,))
    >>> family.pivots
    (2*a - 2*t, a/2 + t/2)
    >>> case=family.specialize(1,F(3,4))
    >>> case.pivots,case.canonical_ranks
    ((Fraction(1, 2), Fraction(7, 8)), (0, 2, 4))
    >>> print(case.chain())
    C(L0) * C(L2) * C(L4)
    >>> case.selection().verify()
    True
    >>> equal_components(-1).specialize(1,F(3,4)).flag.basis[0]
    (1, 0, 1, 0)

### The equality wall

At $t=3a/5$, both quotient slopes coincide. A saturated extension
of semistable Euclidean lattices of the same slope mu is semistable:
for any nonzero sublattice M, let $N=M\cap W$ and P be its
image under orthogonal projection to $L/W$. The kernel N and image P
are lattices, and ranks add. Orthogonal projection is contractive;
using a basis of N and lifts of a basis of P, the volume formula
gives $\mathrm{covol}(M)\ge\mathrm{covol}(N)\mathrm{covol}(P)$. The rank-zero factor is 1.
Semistability bounds the two factors below by $\exp(\mu\mathrm{rank}\quad N)$
and $\exp(\mu\mathrm{rank}\quad P)$. Thus $\mathrm{slope}(M)\ge\mu$. The volume formula for
the full saturated extension gives $\mathrm{slope}(L)=\mu$. The same argument
applies inside any quotient, so consecutive tied blocks merge.

    >>> wall=family.specialize(5,3)
    >>> wall.flag.canonical,wall.canonical_ranks
    (False, (0, 4))
    >>> print(wall.chain())
    C(L0) * C(L4)
    >>> family.specialize(1,F(1,2)).canonical_ranks is None
    True

The low-rank certifier rejects a strict flag at equality; it is
the extension argument, not a failed search, that establishes
semistability. Below the threshold the proposed mixed flag fails.
This module intentionally makes no claim about the full canonical
filtration there (even at zero coupling). The separate
[complete symmetry classification](equal-family-classification.md)
proves semistability throughout that region without changing this API. At invalid parameters
it rejects rather than extrapolating through a singular metric.

    >>> family.specialize(1,1)
    Traceback (most recent call last):
    ...
    ValueError: Require a>0 and 0<=t<a

## 44. A collective rank-six family

Use the unimodular component basis $`B=(e_1+e_2+e_3,e_2,e_3)`$.
In that basis prescribe $A=TDT^T$, where

$$
T=\begin{pmatrix}1&0&0\cr x&1&0\cr y&z&1\end{pmatrix},\qquad D=\mathrm{diag}(p,q,r)
$$

and $p,q,r\gt 0$ with x,y,z arbitrary real scalars (rational in
the executable specialization). Return $K=B^{-T}AB^{-1}$.
Explicitly A has entries

$$
\begin{aligned}
A_{11}&=p,& A_{12}&=px,& A_{13}&=py,\cr 
A_{22}&=px^2+q,& A_{23}&=pxy+qz,& A_{33}&=py^2+qz^2+r.
\end{aligned}
$$

Subtracting the first projection leaves

$$
\begin{pmatrix}q&qz\cr qz&qz^2+r\end{pmatrix},
$$

and subtracting the second leaves r. These are exact symbolic
cancellations, not fits to samples. The triangular congruence
also proves positivity iff $p,q,r\gt 0$. The proposed full strict
flag has ranks 0,2,4,6 iff $p\lt q\lt r$ on that domain.
For $p\le q\le r$, merge adjacent equal pivots using the extension
argument above; decreasing pivots leave this flag inconclusive.
There is no assertion that arbitrary coupling produces this flag.

    >>> from lattice_filtration_equations.parametric import collective_components,H
    >>> family=collective_components()
    >>> family.verify_identities()
    True
    >>> family.quotient_determinants
    (3*p**2, 3*q**2, 3*r**2)
    >>> case=family.specialize(1,4,F(39,4),1,0,F(1,4))
    >>> from lattice_filtration_equations.collective import COLLECTIVE_K
    >>> from lattice_filtration_equations.coupled_examples import block_gram
    >>> case.flag.gram==block_gram(COLLECTIVE_K)
    True
    >>> [str(q.det_squared) for q in case.flag.quotients]
    ['3', '48', '4563/16']
    >>> print(case.chain())
    C(L0) * C(L2) * C(L4) * C(L6)

The general diagonal and cross scalar terms are retained individually
as expressions in the original coordinates. Their sum cancels to p.
The universal identity checks the actual coefficient-column pullback
against pH. At specialization the existing typed map layer verifies
the sum of three inclusions against the adapted inclusion composed
with the basis change:

    >>> from lattice_filtration_equations.symbolic_maps import prove_equal
    >>> f,g,metric=case.typed_pullback()
    >>> print(f)
    (f1 + f2 + f3)
    >>> print(g)
    (i ; b)
    >>> prove_equal(f,g)
    True
    >>> diag,cross,total=metric.multiples_of(H)
    >>> tuple(map(int,diag)),tuple(map(int,cross)),int(total)
    ((16, 5, 10), (-10, -22, 2), 1)
    >>> sum(diag),sum(cross)
    (Fraction(31, 1), Fraction(-30, 1))

The symbolic identity is universal on the domain; the typed witnesses
are exact only at their given specialization. Graph selection uses
actual C,I,O,+,*,- with restored interfaces and is separate from the
metric and map witnesses.

    >>> selection=case.selection()
    >>> selection.verify()
    True
    >>> print(selection.target)
    C(Z) * C(W) * C(L)
    >>> family.specialize(1,1,3,-2,F(1,3),0).canonical_ranks
    (0, 4, 6)
    >>> family.specialize(1,3,2,0,0,0).canonical_ranks is None
    True

At matched candidate budgets the original example still separates
pairwise and collective discovery. This is not a timing comparison.

    >>> from lattice_filtration_equations.discovery import discover_block_flag
    >>> pair=discover_block_flag(case.flag.gram,max_candidates=1000,max_support=2)
    >>> collective=discover_block_flag(case.flag.gram,max_candidates=1000,max_support=3)
    >>> pair.found,pair.examined,collective.found,collective.examined
    (False, 54, True, 18)

Run python -m lattice_filtration_equations.parametric for the symbolic
checks, specializations and matched graph-saturation budgets.
No existing graph rules or upstream dependency revision are changed.
The Lean arithmetic covers the linear threshold and coordinate
cancellation, not the Euclidean extension theorem or the SymPy checker.

**Python example source:** [`parametric.py`](../src/lattice_filtration_equations/parametric.py)
