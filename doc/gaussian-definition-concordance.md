# LIII. One Gaussian law in two coordinate frames

Take the rank-two lattice from [LII](lattice-conventions-concordance.md).
Its original Gram matrix is $G$ with diagonal two and cross
entry one. Choose a Gaussian whose dual-coordinate weighting
form is $\alpha D$, with $D=\mathrm{diag}(1,2)$ and
$\alpha=\log(16)/\pi$. The center in these coordinates is
$(1/2,0)$. These choices give a fixed mathematical example,
not a procedure for drawing from the law.

The primal-coordinate operator, after multiplying by $\alpha$,
is $G^{-1}D^{-1}$. This matrix is not symmetric in ordinary
coordinates. Multiplying it on the left by $G$ gives a symmetric
matrix, as required for self-adjointness in the original metric.
The primal exponent Gram divided by $\alpha$ is $GDG$.

    >>> from lattice_filtration_equations.gaussian_conventions import covariance_witness, mass_witness
    >>> ordinary, relative, primal = covariance_witness()
    >>> ordinary, relative, tuple(tuple(map(str, r)) for r in primal)
    (False, True, (('6', '6'), ('6', '9')))

Set $q=1/16$. For this diagonal dual form the normalizer is
the product of a half-shifted horizontal mass and a centered
vertical mass, with bases $q^{1/4}$ and $q^2$, respectively.
Certified rational intervals show that it exceeds one but is
strictly below the centered normalizer for the same form.
The two largest individual weights are each $1/2$, so both
normalized point probabilities are below $1/2$.
Dividing by the centered normalizer instead would give total
mass strictly below one.

    >>> normalizer, diagonal_support, cross_support, same, different = mass_witness()
    >>> normalizer, diagonal_support, cross_support
    ((True, True), (), (('left:0', 'right:1'), ('left:1', 'right:0')))
    >>> tuple(map(str, same)), tuple(map(str, different))
    (('1/512', '1/512'), ('1/8192', '1/32'))

The graph residual from LII checks for cross pairings by
subtracting the diagonal stars from the full exponent support.
A zero residual, in this fixed frame, permits the diagonal
factorization after verifying the exact values. Keeping the same
diagonal entries and adding cross coefficient one gives two
residual edges and breaks that simplification. The last line
compares weights at centered offsets $(1/2,1)$ and $(1/2,-1)$,
without discarding a cross term. In dimension two, inspecting
the matrix is shorter; the support test is reusable for a larger
given frame. It cannot certify the size of the normalizer.

## Definition 1.3: an operator is not an exponent Gram matrix

Let $b$ be the original inner product on $\Lambda_\mathbb R$,
let $\Sigma$ be positive definite and self-adjoint with
respect to $b$, and let $c$ be any point of the real span.
On the metric dual $\Lambda^\sharp$ the law assigns to $y$
a probability proportional to
$e^{-\pi b(y-c,\Sigma^{-1}(y-c))}$.
It is the inverse operator which appears in the exponent.
The center need not be a lattice point and the support is
the dual lattice, not a translated set of points.

Let $F$ be the positive definite bilinear form
$F(u,v)=b(u,\Sigma^{-1}v)$. Sum the weights to get
$\rho_F(\Lambda^\sharp-c)$. This sum is finite and positive:
in any integral basis of the dual lattice, the exponent
form bounds a positive scalar multiple of squared Euclidean
length, and translation by a fixed center changes the
comparison only by a finite factor. For example
$\lVert z-d\rVert^2\ge\lVert z\rVert^2/2-\lVert d\rVert^2$;
a product of convergent rank-one Gaussian sums is a
summable bound for the lattice series. At least one strictly
positive term gives positivity. Thus the exact probability is

$$
\frac{e^{-\pi F(y-c,y-c)}}{\rho_F(\Lambda^\sharp-c)} .
$$

This ratio normalizes the full law mathematically. No sample
generation or other operational method is intended.

## Two coordinate frames and the sign of the shift

Take $G$ to be the original Gram matrix in primal coordinates.
If $A$ is the matrix of $\Sigma$ in those coordinates, the
symmetry condition means $GA=A^T G$; it does not mean $A=A^T$.
The primal exponent Gram matrix is $GA^{-1}$. The columns of
$G^{-1}$ are the metric dual basis, so $y=G^{-1}k$ for
integral dual coefficients $k$. Write $d=Gc$ in these
coordinates. Pulling back the exponent gives

$$
F(y-c,y-c)=(k-d)^T (GA)^{-1}(k-d).
$$

Indeed $G^{-1}$ is symmetric, and the congruence of $GA^{-1}$
by $G^{-1}$ is $A^{-1}G^{-1}=(GA)^{-1}$. Thus the shape
form on primal vectors has matrix $GA$, and the exponent on
abstract dual coefficient vectors uses its inverse. Neither
$A$ nor $GA$ is the dual exponent matrix itself.

For $\Sigma=s^2 I$ the exponent reduces to $b(y-c,y-c)/s^2$.
The scalar law in Appendix A.2 is exactly this convention,
with $\rho_s(\Lambda^\sharp-c)$ in the denominator.
The coset sign comes from translating $y$ to $y-c$.
An overall change of sign of the whole shift gives equal
Gaussian mass by negation symmetry, but replacing the
shifted normalizer with the centered one does not in general
preserve normalization.

## Source concordance and what is checked

Source: [Paper 1](source-proof-index.md), Definition 1.3 on
printed p. 15, with the scalar notation on p. 247.

| Printed convention | Upstream correspondence |
| --- | --- |
| The exponent is evaluated on dual points using the inverse of the positive symmetric operator relative to the original form | `IntLat.gaussProb` in `QLStatement/P01/Data/Integral.lean` defines a mathematical Gaussian share using `ofDual` to represent the point. |
| Metric self-adjointness, change of coordinates, and existence of the normalized law | `posDef_mul_iff_pair`, `quad_inv_mul` and `summable_sharp` in `QL/P01/Sampler/Width.lean` give the matrix comparison, transported exponent, and summability. The corresponding change of coordinates in `map_ints_sharpLaw` matches the two forms above. No operational claims from that module are included here. |
| Exact scalar and form law probabilities | `latticeGaussian_real` in `QL/Lattice/Gauss/Mass/Basic.lean` and `formLaw_real` in `QL/Gauss/Form/Basic.lean` divide the point weight by the appropriate shifted mass. |

Local Lean reuses the finite paired-sum theorem from
[L](gaussian-subspace-translation.md) to make the comparison
strict when one tagged finite weight is strictly larger.
This models adding a positive contribution to an existing
finite sum. It does not assert termwise order between a
shifted and a centered mass, or verify convergence.
