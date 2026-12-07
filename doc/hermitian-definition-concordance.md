# XLIII. Hermitian metrics, degrees, and the change of convention

Take a field with one real and one complex place, for example
$E=\mathbb Q(\alpha)$ with $\alpha^3=2$. A real and a complex
Gram determinant of $8$ and $5$ do **not** enter with equal
weight. The product obtained by clearing the logarithmic denominator
is $8\cdot5^2$. If the top ideal has norm $2$, the result is $800$.

```py
>>> from lattice_filtration_equations.slope_place_concordance import mixed_place_example
>>> r = mixed_place_example()
>>> r.field_degree, int(r.ambient), int(r.kernel), str(r.quotient)
(3, 800, 64, '25/2')
>>> r.ambient == r.kernel*r.quotient
True
>>> int(r.wrong_ambient), int(r.wrong_quotient)
(160, 27)

```

The exact example checks a mixed-place input, not a reconstruction
of a number field or its full lattice software.

## Definition 10.3: objects and operations

[The pinned paper, printed pp. 54–55](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
uses the ring of integers $\mathcal O$ of a number field $E$.
For its Archimedean places $v$, the local degree $N_v$ is one
at a real place and two at a complex place. Write $N=[E:\mathbb Q]$;
it is the sum of the $N_v$. Every weighted mean divides the
weighted sum by $N$. The module is finitely generated projective,
not assumed to have a free integral basis. Its rank is dimension
over $E$ after extending scalars; its underlying abelian rank
is $N$ times that number.

The metric is specified separately on each completion, using a
positive symmetric real form or a positive Hermitian form.
A submodule carries the restricted metric; its saturation is the
intersection of its $E$-span with the ambient lattice. For a
saturated submodule $W$, $M/W$ is torsion-free with the local
orthogonal-complement metric. A projection matrix on coefficients
does not by itself determine that metric: an adapted Gram
gives a Schur complement, not in general a principal block.

The integral dual is $\mathrm{Hom}_{\mathcal O}(M,\mathcal O)$
with its local dual norm. This is not the primal metric adjoint.
Tensor and exterior powers use the induced metrics. For wedges,
the squared norm of a decomposable vector is its Gram determinant;
in particular the rank-one top exterior power keeps the correct
covolume convention. An operator norm is taken at a single place
before averaging its logarithm; the zero map has extended
log norm $-\infty$ in the paper. These operations are used
respectively in [XXXII](degree-laws-translation.md),
[XXXIII](slope-duality-translation.md),
[XXXIV](degree-products-translation.md), and
[XXXVIII](slope-vanishing-translation.md).

For $0\ne x\in I$ in a fractional ideal, $(x)\subseteq I$ and
$\mathrm{Nm}((x))=\lvert\mathrm{Nm}(x)\rvert\ge\mathrm{Nm}(I)$.
Since complex conjugate embeddings have equal absolute values,
the archimedean mean of $\ln|x|_v$ is
$\ln\lvert\mathrm{Nm}(x)\rvert/N$. This gives (10.1), including
its inequality direction.

## Definition 10.4: from a top line to the two extrema

Write the top line as $\mathfrak a w$ and put
$D_v=\lVert w\rVert_v^2$. The rank-one formula in Definition
10.4, applied to this line, is equivalently

$$
\exp(-2N\deg M)=\mathrm{Nm}(\mathfrak a)^2
 \prod_v D_v^{N_v}.
$$

With an adapted pseudo-basis the ideal is the product of its
coefficient ideals, and each $D_v$ is the Gram determinant.
Changing $w$ to $\lambda w$ changes the ideal to
$\lambda^{-1}\mathfrak a$. The squared ideal norm gains a
factor $\lvert\mathrm{Nm}(\lambda)\rvert^{-2}$; the metric
product gains the reciprocal by the weighted embeddings.
So the degree is independent of the generator. Under extension
of scalars to a number field $L/E$, the ideal norm is raised to
the power $[L:E]$, and the weighted local dimensions above each
place sum to $[L:E]N_v$. Both numerator sums and the denominator
scale by the same factor. The standard metric on $\mathcal O^r$
has degree zero (unit Gram and ideal).

For a nonzero lattice the slope is degree divided by **module**
rank. At rank $g$, $d_M(g)$ is defined as a supremum over
saturated submodules; Finiteness in 10.5 makes this an attained
maximum. In particular $d_M(0)=0$ and $d_M(r)=\deg M$.
The maximum slope is the maximum over nonzero saturated
submodules, and the minimum slope is the minimum over nonzero
saturated quotients. The latter is attained by Additivity and the
rank maxima: for each quotient rank, minimizing quotient degree
means maximizing the degree of the kernel at its complementary
rank. Thus neither extremum should be computed by merely taking
a minimum/maximum of the unnormalized degrees. The whole lattice
is allowable on each side, so its slope lies between them.
Semistability means its slope equals the maximum; it also equals
the minimum in that case, since every shortfall in a quotient
is an excess in its kernel by Additivity. Degree zero for the
zero lattice is not a slope; use the stated empty extrema
$-\infty,+\infty$.

## Euclidean rank and covolume are a different convention

For $\mathcal O=\mathbb Z$ this is precisely the usual Euclidean
metric, rank and covolume: $\deg X=-\ln\det X$ and
$\mu(X)=-\ln\mathrm{nd}(X)$. A primitive sublattice and a saturated
$\mathbb Z$-submodule mean the same thing. The inner product
identifies the integral dual with the dual lattice in the real
span. In contrast, at a general number field, for the Euclidean
realization given by the mean of squared norms, let $c_E$ be the
covolume of the ring of integers with that same mean normalization.
Then (see [XXXV](slope-finiteness-translation.md))

$$
\det_{\mathbb Z} M=c_E^{r}\exp(-N\deg M).
$$

Consequently the associated Euclidean slope of a nonzero module is
$\mu(M)-\ln(c_E)/N$. This common offset preserves slope comparisons
**among the corresponding modules**. It does not identify maxima
over all Euclidean sublattices with maxima over submodules.
The latter collection may be strictly smaller. The special
invariance argument of Theorem 10.1 explains when the Euclidean
canonical terms of a cyclotomic module lattice are themselves
submodules; it is not a change of rank by notation.

## Exact check and role of the graph

Use $M=(\alpha)e_1+\mathcal O e_2$, a saturated first coordinate
kernel, and these real and complex Gram matrices:

$$
G_{\mathbb R}=\begin{pmatrix}4&2\cr2&3\end{pmatrix},
\qquad G_{\mathbb C}=\begin{pmatrix}2&i\cr-i&3\end{pmatrix}.
$$

Their determinants are $(8,5)$, the kernel determinants are
$(4,2)$, and the quotient determinants are $(2,5/2)$. The kernel
ideal has norm $2$, while the quotient is free. The first
control drops the second complex embedding slot, giving a
product of $160$ instead of $800$. This is an incorrect
numerator at the fixed field degree $3$, not an alternate
normalization for the same field. The second control uses the
principal blocks $(3,3)$ in place of Schur complements, giving
$27$ instead of $25/2$ for the quotient.

The graph subtracts all incorrectly assigned place-to-embedding
slot edges from a frozen rectangle and takes the product of
determinants carried by the surviving edges. Distinct slots
are essential: parallel copies of the same Boolean edge would
collapse. This is incidence bookkeeping, not a deduction of
local degrees, ideal norms, or determinants. The exact weighted
power product is shorter by direct arithmetic on the same
inputs. The graph and ordinary calculation are retained as alternative derivations.

## Upstream concordance and local scope

The upstream [Hermitian basic objects](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Basic.lean)
use a finitely generated module in ambient coordinates.
[TopPower](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/TopPower.lean#L237-L253)
proves the pseudo-basis Gram formula and specializes to the ideal
line. [Covolume](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Covolume.lean#L118-L127)
uses the ring covolume factor explicitly. The source index links
the earlier exact quotient, norm, index and dual proofs.
Local Lean checks only the cancellation and common-offset
order facts in integer ledgers, not the number-field identities.

Run `python -m lattice_filtration_equations.slope_place_concordance`.

**Python example source:** [`slope_place_concordance.py`](../src/lattice_filtration_equations/slope_place_concordance.py)
