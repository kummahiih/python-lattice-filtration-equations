# XLV. Successive determinants, minima, and rank thresholds

Give a coordinate lattice lengths $(1,2,2,4)$ and set $\lambda=2$.
The score ratio $\lambda^{\mathrm{rk} W}/\det W$ is maximal at
ranks $1,2,3$, all with the same value $2$. The canonical cut
takes rank $3$. Both tied slots contribute a factor of one,
but they must be kept to recover the cut's rank.

```py
>>> from lattice_filtration_equations.slope_successive_determinants import normalized_product, skew_chain_control
>>> r = normalized_product((1, 4, 4, 16), 4)
>>> r.cutoff_rank, r.maximizing_ranks, int(r.maximum_sq), int(r.determinant_sq)
(3, (1, 2, 3), 4, 256)
>>> tuple(map(str, r.dual_sq))
('1/16', '1/4', '1/4', '1')

```

The checker uses squared units and a supplied profile;
Cauchy–Binet proves the profile for a diagonal Gram as in XXXIX.
It does not estimate an infinite sum or search a lattice.

## Definition 11.3

The [pinned source, pp. 61–62](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
uses the Gaussian mass
$\rho_\sigma(Z)=\sum_{x\in Z}\exp(-\pi\lVert x\rVert^2/\sigma^2)$
on a countable set, with positive width $\sigma$.
The successive minimum $\lambda_j(X)$ is the least radius
whose lattice vectors span at least $j$ dimensions.
This minimum is attained for $1\le j\le\mathrm{rk} X$ by
discreteness. The smoothing parameter $\eta_\epsilon(X)$
is the least positive $s$ for which
$\rho_{1/s}(X^*\setminus\lbrace 0\rbrace)\le\epsilon$ (for positive
$\epsilon$ and nonzero lattice here).
It concerns the **dual**, removes zero before comparing mass,
and uses the **reciprocal** width. It is not the determinant
quantity $\eta_{\det}$ from Definition 11.1.

## Corollary 11.4(a): invert the cutoff and group equal slopes

Write $\alpha_i=\mathrm{nd}(X_i/X_{i-1})$. The reversal of
the logarithmic threshold in 10.8(b) gives $X^{\le\lambda}=X_i$
when $\alpha_i\le\lambda\lt \alpha_{i+1}$, with endpoints $0$
and $+\infty$. Thus $\mathrm{nd}_j$ is the smallest positive
$\lambda$ at which the cut reaches rank $j$: it equals the
$\alpha_i$ of the step containing the rank slot $j$.
Duality reverses the order of the pieces and reciprocates the
$\alpha_i$, so $\mathrm{nd}_j(X^*)=1/\mathrm{nd}_{r+1-j}(X)$.
By determinant additivity in logarithmic units, multiplying all
slots gives $\det X$: each piece determinant is its normalized
determinant raised to its rank.

Exponentiating the maximal-score result of 10.7(b), the
ratio for all sublattices is greatest at $W=X^{\le\lambda}$.
The product of its slots gives its covolume, so exactly the
slots with $\mathrm{nd}_j\le\lambda$ contribute a factor
$\lambda/\mathrm{nd}_j$; the other factors are one. This yields
the equality in (11.2):

$$
\max_{W\subseteq X}\frac{\lambda^{\mathrm{rk} W}}{\det W}
=\prod_{j=1}^r\max\lbrace 1,\lambda/\mathrm{nd}_j(X)\rbrace
\le \rho_\lambda(X).
$$

For the inequality, the lattice Poisson identity of the
[source's Lemma A.2(a)](gaussian-mass-translation.md) gives
$\rho_\lambda(W)=\lambda^{\mathrm{rk} W}\rho_{1/\lambda}(W^*)/\det W$,
using the dual in its own real span. The zero dual vector
alone contributes one; positivity and $W\subseteq X$ give the
remaining comparison. This invokes Poisson summation; the
finite slot product is not a proof of that identity.

## Corollary 11.4(b): squeeze the rank by two different cuts

If $\mathrm{rk} Y_{i-1}\lt j\le\mathrm{rk} Y_i$ in a primitive
flag, let $U=\max_{i'\le i}\eta_{\det}(P_{i'})$, where
$P_{i'}=Y_{i'}/Y_{i'-1}$. By 11.2(c) the prefix has
$\eta_{\det}(Y_i)\le U$, so 10.7(b) puts $Y_i$ inside the
cut at $U$. Its rank forces $\mathrm{nd}_j(X)\le U$.

For the other direction, put $L=\min_{i'\ge i}\mathrm{nd}_{\min}(P_{i'})$.
The quotient tail has minimum normalized determinant at
least $L$ by 11.2(c). At any positive $\lambda\lt L$ its minimum
is strictly above $\lambda$, so the cut is contained in $Y_{i-1}$.
Its rank is less than $j$, giving $\mathrm{nd}_j(X)\gt \lambda$
for all such $\lambda$, hence $\mathrm{nd}_j(X)\ge L$.
For a basis flag the quotient of each step is rank one and
its generator is the orthogonal Gram–Schmidt vector, giving
the stated suffix minimum and prefix maximum of their lengths.

A control uses squared piece lengths $(5,4/5)$ for the flag
choosing the first coordinate in the Gram
$\begin{pmatrix}5&1\cr1&1\end{pmatrix}$; the true canonical squared
slots are $(1,4)$ by the integral shear $4x^2+(x+y)^2$.
Sorting the Gram–Schmidt lengths does not recover the
canonical slots. Replacing the projected Gram by its
principal block also changes the lower bound.

```py
>>> pieces, nd = skew_chain_control()
>>> tuple(map(str, pieces)), nd
(('5', '4/5'), (1, 4))

```

## Corollary 11.4(c): three geometric comparisons

At radius $\lambda_j(X)$ the vectors found there span at
least $j$ dimensions; by 11.2(a) they are contained in the
cut, which proves $\mathrm{nd}_j(X)\le\lambda_j(X)$.
This inequality can be strict: the rank-two Gram
$\begin{pmatrix}2&1\cr1&2\end{pmatrix}$ has minimum squared
length $2$ and determinant $3$. Its lines have normalized
determinant at least $\sqrt2\gt 3^{1/4}$, so it is semistable
with $\mathrm{nd}_1=3^{1/4}\lt \sqrt2=\lambda_1$.

Minkowski's first theorem applied in the first nonzero
term of rank $m$ bounds its shortest length by
$\sqrt m \mathrm{nd}(X_1)$. For this constant one may use
the cube in orthonormal coordinates in Minkowski's convex
body theorem, then decrease the cube size to its covolume
bound. Since $m\le r$ and $X_1\subseteq X$, this proves the
claimed $\sqrt r \mathrm{nd}_1$ bound for $X$.

For $s=\eta_{1/2}(X)$, adding the zero vector gives
$\rho_{1/s}(X^*)\le3/2$. Apply (11.2) to $X^*$, and
keep the first factor of the product (others are at
least one). Duality gives that factor at least
$\mathrm{nd}_r(X)/s$, hence $(2/3)\mathrm{nd}_r(X)\le s$.
This is a numerical inequality from the preceding proof,
not an algorithm for finding $s$.

## Graph payload and upstream scope

Subtract from the frozen slot row the slots with factor
strictly below one. The residual derives the multiplicative
support and the closed cut's rank on supplied input.
A direct prefix-product calculation returns all maximizing
ranks, while taking only strictly profitable factors returns
the same product but the wrong closed rank at a tie.
Direct comparisons are simpler for a single ordered list;
no graph calculation supplies geometric minima, the
Gaussian inequality or the required Poisson or Minkowski
inputs. The competing derivations are recorded as alternative mathematical arguments.

The original proofs are in
[Profile.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Filtration/Profile.lean#L139-L305),
[Smoothing/Smooth.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Smoothing/Smooth.lean#L79)
and
[Smoothing/Slopes.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Smoothing/Slopes.lean#L22-L43).
They split the order and product proof from the analytic mass
bound and use extended rank-threshold values for the flag bounds.
Local Lean checks only the order squeeze from supplied cutoff
implications, not the analytic premises or metric results.

Run `python -m lattice_filtration_equations.slope_successive_determinants`.

**Python example source:** [`slope_successive_determinants.py`](../src/lattice_filtration_equations/slope_successive_determinants.py)
