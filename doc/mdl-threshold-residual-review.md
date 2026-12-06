# Which threshold deduction survives graph residuation?

Let $M$ be a nonzero Hermitian lattice and fix $t$. Write $H_t$ for
its sublattices whose minimum slope is at least $t$, and $L_t$ for
its saturated submodules whose quotient from $M$ has maximum slope
strictly below $t$. Let $F=M^{\ge t}$. Theorem 10.7(a,b) says that
$F$ lies in both families, every high object is contained in $F$,
and every low object contains $F$.

Let $H_t^\uparrow$ denote all *saturated* common upper bounds of
$H_t$, and $L_t^\downarrow$ all sublattices that are contained in
every element of $L_t$. In the order incidence graph these are the
usual right and left residual families. Then one can genuinely
deduce the two entire cones:

$$
H_t^\uparrow=\lbrace B\text{ saturated}: F\subseteq B\rbrace,
\qquad
L_t^\downarrow=\lbrace Y:Y\subseteq F\rbrace.
$$

Indeed $F$ occurs in both residual tests; all its remaining
comparisons follow by transitivity. Therefore $L_t\subseteq
H_t^\uparrow$ and $H_t\subseteq L_t^\downarrow$. Neither inclusion
is generally an equality. The residual recognizes order, not
the stronger metric slope property. Conventional order theory is
entitled to the same reusable cone lemma. The category expression
can compute both cones once a threshold interface is admitted,
but cannot infer the admissibility that produced the interface.

## An exact Hermitian counterexample on both sides

Use the Euclidean lattice $M=\mathbb Z^2$ with Gram matrix
$\begin{pmatrix}5&1\cr1&1\end{pmatrix}$ and saturated first coordinate
line $A=\mathbb Z e_1$. The squared norm is $4x^2+(x+y)^2$, so every
nonzero vector has squared norm at least one, attained by $e_2$.
The squared determinants of $M,A,M/A$ are $4,5,4/5$, respectively.
The quotient metric is the orthogonal one, giving the Schur
complement rather than the second principal block.

>>> from fractions import Fraction as Q
>>> from lattice_filtration_equations.transformations import Lattice, prefix_inclusion, prefix_quotient
>>> m = Lattice("M", ((5, 1), (1, 1)))
>>> a = prefix_inclusion(m, 1, "A").source
>>> quotient = prefix_quotient(m, 1, "M/A")
>>> m.det_squared, a.det_squared, quotient.map.target.det_squared
(Fraction(4, 1), Fraction(5, 1), Fraction(4, 5))
>>> quotient.verify()
True

**High-family residual.** The shortest vector has norm one and
the normalized full determinant exceeds one, so $\mu_{\max}(M)=0$.
Take $t=-\tfrac12\ln(9/10)\gt 0$. The cut is zero, hence every saturated
$B$ belongs to $H_t^\uparrow$. But $\mu_{\max}(M/A)=
-\tfrac12\ln(4/5)>t$, so $A\notin L_t$. The strict comparison is
exact without evaluating logarithms:

>>> quotient.map.target.det_squared < Q(9, 10) < 1
True

**Low-family residual.** The largest normalized determinant of
a nonzero quotient is two: for any primitive rank-one kernel,
its length is at least one and the rank-one quotient has determinant
$2/\mathrm{length}$, with equality at the kernel $\mathbb Z e_2$.
The full-rank quotient by zero has normalized determinant $\sqrt2$,
which is smaller. Thus $\mu_{\min}(M)=-\ln2$. Take
$t=-\ln2$ and $F=M$. Every sublattice is in $L_t^\downarrow$, but
$\mu_{\min}(A)=-\tfrac12\ln5\lt t$ and hence $A\notin H_t$:

>>> a.det_squared > 2**2
True

The executable values check the supplied metric and signs. The
global shortest and quotient extremum are proved above, not inferred
from a finite catalogue, and the graph is not a substitute for them.
This is a candidate review control, not a scored proof record.

## The residual on the same small order interface

Use only the named terms $0,A,M$, with disjoint label domains on
the two sides. The inclusion graph contains each pair $X\subseteq Y$.
In the first test the admitted high family is the singleton
$\lbrace0\rbrace$. In the second the admitted low family is
$\lbrace M\rbrace$. Both residuals include $A$, confirming that
the purely order answer does not give the absent metric membership.

>>> from category_equations import from_operator
>>> from lattice_filtration_equations.semantics import context_equal
>>> _, O, C = from_operator(lambda left, right: None)
>>> labels = ("0", "A", "M")
>>> def rect(left, right):
...     return O * (C(*("L:"+x for x in left)) * C(*("R:"+y for y in right))) * O
>>> incidence = C()
>>> for i, x in enumerate(labels):
...     for y in labels[i:]:
...         incidence += rect((x,), (y,))
>>> right = tuple(y for y in labels if context_equal(rect(("0",), (y,)) - incidence, C()))
>>> left = tuple(x for x in labels if context_equal(rect((x,), ("M",)) - incidence, C()))
>>> right, left
(('0', 'A', 'M'), ('0', 'A', 'M'))

This is an actual category-equation residual on a small supplied
interface. The proof of the cones applies to the whole ordered
family, so it does not depend on this restriction. Local Lean
checks exactly the cone deduction from membership and transitivity,
not the hypotheses that slopes supply in a general lattice.
