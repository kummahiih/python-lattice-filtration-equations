# LXXII. Chart coefficient spaces and tensor norm bounds

Source: Fact 21.5, Lemma 21.6 and Proposition 21.7, pinned PDF
pp. 131–132. This uses the affine-chart polynomial and span
from 21.4. The dual Cauchy identity, hook-content formula and
unitary representation facts are declared inputs, not verified
by the executable examples.

## Isometric coefficient spaces

Set $r_0=\min(g,\delta-g)$ and $t=g(\delta-g)$. For a
partition $\lambda$ with at most $r_0$ rows, the coefficient
space $X_\lambda$ is the Hilbert–Schmidt space of maps between
the two Weyl modules of shape $\lambda$ on the two coordinate
blocks. The chart matrix $u$ induces a map $V_\lambda(u)$ in
that space. Let $N_\lambda(m)$ be the dimension at width $m$
for the conjugate shape; hook-content gives the product of
$(m+r-j)/\mathrm{hook}(r,j)$ over boxes of $\lambda$.
It is positive exactly when $\lambda_1\le m$.

The determinant of $1+w^*u$ is the inner product of the
two exterior chart vectors. Its $m$-th power is the Gram
kernel of their rectangular powers. Dual Cauchy writes
this power as the sum of the Gram kernels of
$V_\lambda(u)$ with weights $N_\lambda(m)$; partitions
with too many rows factor through the smaller block and
vanish. Therefore mapping a chart power to the vector of its
Schur-map values times the square roots of these weights
extends to an isometry. Indeed, every finite linear
combination has the same squared norm on both sides, so
relations among the spanning powers remain relations.

Each map from a coefficient vector to its matrix coefficient
polynomial is conjugate-linear with the chosen pairing,
equivariant, and nonzero. Its image is therefore an
irreducible copy, and the two-block unitary actions for
distinct labels are inequivalent. A sum of such coefficient
polynomials uniquely determines the coefficients. In
particular, $dim X_\alpha$ is at most the number of degree
$e=\lvert\alpha\rvert$ monomials in $t$ variables, and hence at
most $b_e=\binom{t+e}{e}$. For the Weyl dimension of the
target, split the Weyl dimension factors across the two
blocks of (16.1). Within-block factors give $dim X_\alpha$:
reversing and complementing the first block preserves its
pairwise factors. Every crossing factor is at most twice
the corresponding factor for the rectangular module,
because its numerator for the target is
$2m-\alpha_i-\alpha_{i'}+i+i'-1$ rather than
$m+i+i'-1$, with the same denominator. Multiplying gives
the bound $2^t\dim X_\alpha\dim V_m$.

## Rank and norms with no width gain

For $\sigma_\alpha=R_\alpha^*p_{\nu(\alpha)}$, the chart
pairing is homogeneous of total degree $e$ in its two
arguments. The diagonal unitary scaling of the lower block
splits the rectangle into orthogonal homogeneous-degree
subspaces. The chart span and the uniqueness of bidegree
coefficients force $\sigma_\alpha$ into the product of the
spans of degrees at most $e$. Each such span has dimension
at most $b_e$, by counting monomials up to total degree
$e$. Thus its tensor rank is at most $b_e$.

For one fixed size-$c$ difference minor, expand the
determinant by choosing rows and columns for one matrix and
using the complementary rows and columns for the second
matrix. Each minor is a signed coordinate of an exterior
chart vector. Distinct minors selected on one side give
distinct coordinates, and complementing is a bijection on
the selected terms. The resulting coefficient tensor is a
signed matching of two orthonormal subfamilies. Its operator
norm is one, including the size-zero case. Their tensor
product before projection has operator norm one; projecting
both factors onto the rectangle does not increase this
norm. By evaluation on the spanning chart powers, the
projection is exactly $\sigma_\alpha$. From the singular
values, the squared Frobenius norm is at most rank times
squared operator norm. The squared trace norm is at most
rank times squared Frobenius norm by Cauchy–Schwarz. This
proves the bounds $b_e$ for squared Frobenius and $b_e$ for
trace norm before the width gain.

## Gain from the same polynomial at smaller width

If $e\gt 0$, set $a=\alpha_1$ and
$q=(a+r_0-1)/(m+r_0-1)$. The same difference polynomial is
realized at widths $a$ and $m$. In their two-fold chart
coefficient spaces it has one common family of tensors
$Z_{\lambda,\mu}$ by uniqueness, supported on bidegrees
adding to $e$ and shapes of width at most $a$. The squared
Frobenius norm at width $m$ is the sum of their squared norms
divided by $N_\lambda(m)N_\mu(m)$, and likewise at width
$a$. These reciprocals come from the square roots in the
isometric chart map, one per factor.

In a single ratio $N_\lambda(m)/N_\lambda(a)$ the hook
lengths cancel. Each factor $(m+x)/(a+x)$, for a box offset
$x=r-j$, is nonincreasing in $x$ on the relevant domain
and $x\le r_0-1$ with $a+x\gt 0$. Thus the ratio is at least
$q^{-\lvert\lambda\rvert}$, and the product of two ratios
is at least $q^{-e}$. Consequently the squared Frobenius
norm is at most $q^e b_e$. Since $q\le r_0a/m\le r_0e/m$,
taking the minimum with the earlier bound and applying the
trace norm inequality proves the claim of 21.7 with $r_0$
in place of its no smaller ambient bound $\delta_0$.
The empty partition has unit norm and requires no ratio
at width zero.

The exact hook arithmetic detects both a reciprocal-width
error and an inadmissible shape with a zero coefficient.
It does not prove the Schur isometry or assign singular
values from graph support.

    >>> from lattice_filtration_equations.tensor_square_norms import hook_content_count, width_ratio_control, monomial_rank_bound
    >>> hook_content_count((1, 1), 1), hook_content_count((1, 1), 3)
    (1, 6)
    >>> width_ratio_control((1, 1), (), 1, 3, 2)
    (Fraction(6, 1), Fraction(4, 1))
    >>> hook_content_count((2,), 1), monomial_rank_bound(4, 2)
    (0, 15)

Lean isolates one cross-multiplied width-factor inequality, not the
chart representation theory or the singular-value bounds.
Run `python -m lattice_filtration_equations.tensor_square_norms`.

**Python example source:** [`tensor_square_norms.py`](../src/lattice_filtration_equations/tensor_square_norms.py)
