# XLIX. Gaussian mass bounds from a geometric cutoff and a basis

Two examples reuse the exact rank-one shell enclosures in
[XLVII](gaussian-mass-translation.md). First use $\Lambda=L=\mathbb Z$
in the usual metric $b$. With $S=(\log256/\pi)b$ the centered
weight at integer $n$ is $(1/256)^{n^2}$. Let $\lambda_0=1$
and $x=\log4$. The nonzero mass fits inside the A.5 bound at $S$;
the tail outside radius $1/2$ fits inside the A.5 bound at $4S$.
If instead we called $2$ a lower bound for the first minimum,
our outside event at width one would omit $\pm1$, whose total
weight is exactly $1/128$.

    >>> from lattice_filtration_equations.gaussian_envelopes import cutoff_witness, skew_witness
    >>> a5_ordinary, a5_scaled, omitted_mass = cutoff_witness()
    >>> a5_ordinary, a5_scaled, str(omitted_mass)
    (True, True, '1/128')

For this witness the hypothesis of A.5 holds without estimating
$\pi$ or a tail numerically. Squaring the trace-and-norm condition
and multiplying by $\log256/\pi$ reduces it to
$1+4\log2+4\sqrt{\log2}\le16\log2$, which follows from
$1/2\lt \log2\lt 1$ by integrating $1/t$ over $[1,2]$.
Also $x=\log4\gt 1$ and $\lambda_1(\mathbb Z)=1$.

For A.6(a) use basis $(1,0),(1/2,1)$. Both orthogonalized lengths
are one. Choose a width with $e^{-\pi/s^2}=1/16$. This has
$s\gt 1$: the first three terms of the exponential series at $3/4$
give more than two, so $\log16\lt 3\lt \pi$.
The conditional horizontal sum is centered for even second
coordinate and half-shifted for odd second coordinate, after
reindexing by integers. Centered domination bounds every row,
but equality fails on the odd rows. Just the two rows with
second coordinate $\pm1$ give a strict lower bound on the gap
between the product of two centered masses and the actual mass.

    >>> from fractions import Fraction as F
    >>> dependence, gap_lower = skew_witness()
    >>> dependence, gap_lower > F(1, 100)
    ((('z2', 'row1'),), True)

The graph residual compares the coefficient-support graph
for the sheared basis with the orthogonal one. Write
`D = O * (C(z1) * C(row1)) * O + O * (C(z2) * C(row2)) * O`
for the diagonal incidence and `G` for the graph with shear.
The computed difference is `G - D`. It extracts the
new edge from the second coordinate to the first row and checks
recovery of the complete sheared incidence with its interfaces.
It does not compute the value $1/2$ or infer parity. Those depend
on the exact rational coefficient, used separately to collapse
the conditional sums to centered and half-shifted classes.
A direct matrix comparison is shorter in dimension two;
the relative graph operation can be reused on a larger frame.

## A.5: distinguish the metric for the weight from the metric for the ball

Let $b$ be the original inner product on the common span of
$\Lambda$ and $L$, and let $S$ be positive definite.
For a set $Z$ write $\rho_S(Z)=\sum_{z\in Z}e^{-\pi S(z,z)}$. Choose $0\lt \lambda_0\le\lambda_1(\Lambda)$ and $x\ge1$.
Relative to the $S$ inner product, $b(z,z)=S(z,Az)$ with
$A$ positive and self-adjoint. In an $S$-orthonormal basis the
trace and operator norm of $A$ are the printed
$\mathrm{Tr}(S^{-1}b)$ and $\lVert S^{-1}b\rVert$.
The printed trace-and-norm hypothesis is

$$
\sqrt{\mathrm{Tr}(S^{-1}b)}+\sqrt{2x\lVert S^{-1}b\rVert}
\le\sqrt{2\pi}\lambda_0 .
$$

At width $\varsigma\gt 0$ in the $S$ metric the weighting form
is $S/\varsigma^2$. The centered quadratic tail in [XLVIII](gaussian-tilt-translation.md)
bounds the fraction of this mass with $b(z,z)\ge\varsigma^2
\lambda_0^2$ by $\epsilon=e^{-x}$. The threshold condition
puts this outside event inside the one bounded in A.2(b);
the ratio of centered to shifted mass there is one because
the center here is zero.

Take $\varsigma=1/2$ to obtain

$$
\rho_{4S}(\lbrace z\in L:\lVert z\rVert_b\ge\lambda_0/2\rbrace)
\le \epsilon \rho_{4S}(L).
$$

For the other assertion set $L=\Lambda$ and $\varsigma=1$.
The event consists precisely of the nonzero lattice points:
the origin fails the positive threshold and every nonzero
point passes it. Write $M=\rho_S(\Lambda\setminus\lbrace0\rbrace)$.
Since the missing origin has weight one, $M\le\epsilon(1+M)$.
Thus $M\le\epsilon/(1-\epsilon)\le2\epsilon$; the last
inequality needs $\epsilon\le1/2$, which follows from $x\ge1$.
This would not be a bound on all nonzero mass if the cutoff
were above the first minimum.

## A.6(a): eliminate one conditional sum at a time

Let $e_1,\ldots,e_m$ be the given basis and $\widetilde e_i$
its Gram–Schmidt vectors. Assume $R_1\gt 0$ and $\lVert\widetilde e_i\rVert\le
R_1\le s$. In orthogonal coordinates the $i$-th coefficient
of $\sum_i z_i e_i$ is $z_i+c_i(z_{i+1},\ldots,z_m)$, so
the Gaussian weight is the product of the one-dimensional
weights at those shifted coefficients with widths
$s_i=s/\lVert\widetilde e_i\rVert$. Note that
$\prod_i s_i=s^m/\det L$.

Fix the outer coordinates and sum first in $z_1$. Only the
first factor depends on $z_1$. By [XLVII](gaussian-mass-translation.md)
its full sum is no more than the centered mass of width
$s_1$, which by centered Poisson is
$s_1(1+\rho_{1/s_1}(\mathbb Z\setminus\lbrace0\rbrace))$.
The same reasoning applies to each next coordinate. Positive
terms justify the iterated sums; no equality with a product
of centered masses is assumed.

For any $a\ge1$, the spacing inequality $n^2-1\ge3(n-1)$
for integers $n\ge1$ gives the rank-one envelope

$$
\rho_{1/a}(\mathbb Z\setminus\lbrace0\rbrace)
\le\frac{2e^{-\pi a^2}}{1-e^{-3\pi}}
\le\frac{201}{100}e^{-\pi a^2}.
$$

For the last constant, $\pi\gt 3$ and the nonnegative terms of
the exponential series through degree four show $e^9\gt 201$,
hence $e^{-3\pi}\lt 1/201$. Since $s_i\ge s/R_1$, every
centered factor is at most
$s_i(1+(201/100)e^{-\pi s^2/R_1^2})$. Multiply and use
centered Poisson once more: $\rho_s(L)=\rho_{1/s}(L^*)
\prod_i s_i$. Cancel the positive product to get the claimed
upper bound

$$
\rho_{1/s}(L^*)\le(1+(201/100)e^{-\pi s^2/R_1^2})^m.
$$

In rank zero the empty product
and the mass are one.

## What carries across XLVII–XLIX

The same finite graph pattern, a frozen relative subtraction with
an explicit ambient incidence frame, isolates the membership edges
in XLVII, the surviving coordinates at the critical tilt in XLVIII,
and the new conditional dependence in XLIX. The mass arguments are
not the same graph identity. Poisson transfers bounds between a
lattice and its dual; Markov gives a tail after reweighting; a
uniform conditional bound lets a triangular sum lose one variable.
For A.6(a), cancellation of the positive determinant factor is
what turns the iterated bound into a dual mass bound. Treat that
as an ordinary scalar cancellation, not as subtraction of a graph.

The skew example distinguishes a useful category-level estimate
from an invalid exact factorization: the edge certifies that a
later coordinate affects an earlier factor in the chosen frame,
and the odd rows certify strict mass loss. Without the graph, one
can see the dependency by inspecting the triangular matrix; without
the rational weight comparison one cannot conclude a strict gap
from graph incidence alone.

## Source concordance and local proof scope

Source: [Paper 1](source-proof-index.md), printed p. 249, Lemma A.5,
Lemma A.6(a) and the auxiliary inequality (A.1).

| Printed argument | Upstream Lean correspondence |
| --- | --- |
| A.5: center the quadratic tail, change its width, and detach the zero mass | `Part1.AppA.conc` transports to coordinates in a basis. `formLaw_ball_tail` provides rescaling, `gaussMass_ball_le` passes to mass at four times the form, and `formMass_sub_one_le` isolates the origin and solves the resulting inequality. |
| (A.1): rank-one envelope | `intMass_mem` uses centered Poisson with an explicit error band based on the geometric tail estimate. |
| A.6(a): peel off the first coordinate, iterate, and use Poisson | `formMass_succ_le` completes the first square and uses its Schur complement for the remaining form. `formMass_le_of_gsSq` iterates; `formMass_inv_le_of_gsSq` cancels the determinant factor. The wrapper `rhoSet_dual_le_of_basis` identifies the form with the lattice and its dual. |

The local Lean slice formalizes only the linear self-bound after
a remainder no larger than half the mass has been supplied in
common integer units. It is not a formalization of Gaussian laws,
the cutoff condition, or Gram–Schmidt summation. The exact branch
checks work on the two small examples above. The proper-subspace
bounds A.6(b) and A.7 are separate.
