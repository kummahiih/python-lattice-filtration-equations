# LXXVII. Flag-line degrees and maximal Weyl slopes

Source: structural Theorem 25.1, Proposition 25.4,
Proposition 25.15 and Fact 25.16, pinned PDF pp. 159–167.
The rational hexagonal part of Example 25.3 is a validation
control, not an additional theorem.
Use 10.5, 15.9, 15.11, 20.2 and 25.5–25.14 as indicated
below; include only the monotonicity of 16.2(a) and its
linear definition in 16.1(c). There is no procedure here
to search for special lattice vectors or integral forms.

## 25.15: from an optimal flag to a degree bound

Let $Y$ be a saturated line in the Weyl lattice of shape
$\nu$ and pick $y\ne0$ in it. Write $Y=\mathfrak c y$
for a fractional ideal $\mathfrak c$. Let the optimal
flag have spaces $X_k$, weights $x_k$ and ranks $g_k$,
and set $x_{\ell+1}=0$. By 25.14 some positive $j$ has
a minimal nonzero isotypic component of shape $\lambda=j\xi^+$.
By 25.5(b) and 25.6 choose an index whose elementary and
equivariant maps have a common nonzero value $z$ at
$y^{\otimes j}$. Its field of definition is the original
field, since both maps are defined over that field.
Its shape satisfies $\lambda\le j\nu$.

The flag value of $y^{\otimes j}$ is $j\lVert\xi\rVert^2$.
The image cannot have a lower flag value. This bound is
already the largest possible value of any tensor of
shape $\lambda$ at that flag. Also each of the nonzero
column lengths of $\lambda$ is a flag rank. Equality
in 25.9(b) therefore makes $z$ a nonzero flag tensor.
For each proper break select a column of that size and
contract all other exterior factors by field-rational
linear forms nonvanishing on their individual lines.
Such choices exist, since coordinate functionals span
after extension to the complex numbers. The result is a
field-rational nonzero vector spanning the remaining
exterior line. Its wedge annihilator recovers $X_k$,
so the flag is defined over the field. The full space is
already rational; no full-size column is required if
the final weight is zero.

Write $W_k=U\cap X_k$, a saturated submodule. The
saturated output line $Z$ is the product of the
determinant lines of these modules by 15.11(b).
The number of columns with length $g_k$ is
$j(x_k-x_{k+1})$. Thus its degree is
$j\sum_k(x_k-x_{k+1})\deg W_k$. These coefficients
are nonnegative. Substituting polygon ordinates gives
an upper bound $j p_U(\xi^+)\le j p_U(\nu)$, where the
evaluation on a real vector is the linear extension
$u(v)=\sum_g(v_g-v_{g+1})u(g)$ with last extra coordinate
zero. Monotonicity in dominance follows by summation
by parts against the nonnegative second differences of
the concave $u$, as in 16.2(a).

Elementary integrality puts $\mathfrak c^j z$ inside $Z$.
Index monotonicity bounds the degree of $Z$ below by
that of this image sublattice. The operator bound at
each place is $d(\nu)^{(j-1)/2}$ and the tensor metric
multiplies norms. Therefore
$\deg Z\ge j\deg Y-(j-1)\log d(\nu)/2$.
Divide by $j$ and relax the error. This gives
$\deg Y\le\sum_k(x_k-x_{k+1})\deg W_k+\log d(\nu)/2$.

If the optimal weights are not constant, subtract their
mean in a compatible basis and clear denominators by a
positive multiplier. This produces integer exponents of
sum zero. Every present tensor weight evaluates
strictly positively on them: the least value before
centering is $\lVert\xi\rVert^2$, and the offset is
$b^2/\delta$ where $b$ is the total degree. Strict
Cauchy–Schwarz gives the strict comparison.
The resulting one-parameter subgroup of the special
linear group contracts $y$, contrary to SL-semistability.
For a constant flag the main degree sum is $b\mu(U)$.

## 25.1(a): amplify the slope, then let the power grow

A chain of saturated modules of the column ranks of
$\nu$ gives a flag line whose degree is the column
multiplicity weighted sum of their degrees, by
15.11(b). The maximal slope is at least this saturated
line's degree.

For the other direction start with an arbitrary nonzero
saturated submodule $S$ of the Weyl lattice. Its
$j$-fold tensor power is saturated, since the base
saturated inclusion splits over the Dedekind ring,
and has slope $j\mu(S)$. Intersect it with each earlier
term of the weak Weyl filtration of the full tensor
power. The ambient tensor lattice intersects its
representation in the tensor power of the Weyl
lattice; this follows by tensoring a module splitting
of the original saturated inclusion. Additivity gives
a nonzero successive quotient of slope at least the
average $j\mu(S)$. Its map to the appropriate target
Weyl lattice is injective by the ordered kernel
description and is lattice-valued by elementary
integrality. Image and saturation index bounds and
the norm estimate in 25.6 give
$j\mu(S)-(j-1)\log d(\nu)/2\le\mu_{\max}(L_\lambda)$.

Fact 25.16 is the supplied Minkowski variant: a rank-$r$
lattice over a field of degree $N$ and discriminant
$\Delta_E$ has a saturated line of degree at least its
maximal slope minus $\log r/2+\log|\Delta_E|/(2N)$.
Apply it to the target, whose largest line degree is
bounded by 25.15. As $r\le d(\lambda)$, the resulting
upper bound is
$p_U(\lambda)+\log d(\lambda)+\log|\Delta_E|/(2N)$.
Dominance gives $p_U(\lambda)\le j p_U(\nu)$.
The pair factors defining $d(\lambda)$ have a fixed
number at fixed rank and grow at most linearly in $j$,
so their logarithmic sum is $O(\log j)$. Divide by
$j$ at fixed field and fixed shape and let it tend to
infinity; the logarithmic residual and discriminant
term disappear. This gives
$\mu_{\max}(L_\nu)\le p_U(\nu)+\log d(\nu)/2$.

## 25.4 and structural 25.1(b): existence of an integral form

Over the specified $O_N$, let the rank be $r$ and the
underlying Euclidean rank $s=rN$. Normalized trace and
the place norm convention are those of 15.2 and 15.5.
For the largest line degree $d_M(1)$, the lower length
bound from 15.5 is $\exp(-d_M(1))$. The supplied
transference inequality between the first primal and
last dual successive minima has product at most $s$,
so there exist $s$ independent integral dual functionals
of Euclidean dual norm at most $s\exp(d_M(1))$.
Normalized trace identifies them with field-linear
functionals $\chi_i$ into the trace dual, and each
$2\chi_i$ is integral. They span over the field:
their trace representatives already span the rational
dual, and the trace pairing identification is
nondegenerate. Select a field basis of $r$ of them.
Passing from the mean squared norm to any place
costs a factor $N$. The sum of the squares of the
doubled basis functionals is positive definite at every
place and integral, and its operator norm is at most
$4rNs^2\exp(2d_M(1))=4r^3N^3\exp(2d_M(1))$.

For the Weyl lattice, apply 25.15 to this line degree
to obtain the bound
$2p_U(\nu)+\log d(\nu)+\log(4r^3N^3)$
for the logarithm of the norm of some form. The minimum
is attained: bounded norm gives bounded integral
coefficient values at every place on a fixed integral
basis, hence finitely many forms below any fixed bound.
The slope lower bound for each form is 15.9(a), via
the integral injection into the dual, image norm, and
index. This closes the structural comparison only.

## Rational hexagonal check

The determinant-one hexagonal Gram matrix is
$1/\sqrt3$ times the matrix with diagonal 2 and
off-diagonal 1. The fourth power of length is
$4(x^2+xy+y^2)^2/3$. Away from zero the quadratic is
a positive integer because four times it is
$(2x+y)^2+3y^2$. A coordinate axis attains one and
is primitive. Thus the largest line degree over the
rationals is $-\log(4/3)/4$, while the total degree
and canonical polygon are zero. At a positive
rank-one column multiplicity the rank-one flag term
does not reach that polygon. The finite arithmetic
control does not assert anything about scalar extension.

    >>> from lattice_filtration_equations.hexagonal_slope_control import determinant_one, norm_fourth
    >>> determinant_one(), norm_fourth(1, 0), norm_fourth(1, -1), norm_fourth(1, 1)
    (Fraction(1, 1), Fraction(4, 3), Fraction(4, 3), Fraction(12, 1))

Lean isolates positivity of the weighted sum of two nonnegative
integer squares, with one supplied as positive. It does not
formalize the norm-limit comparison. Run
`python -m lattice_filtration_equations.hexagonal_slope_control`.

**Python example source:** [`hexagonal_slope_control.py`](../src/lattice_filtration_equations/hexagonal_slope_control.py)
