# L. Gaussian mass of a proper subspace

Take the integer plane and its horizontal axis $E$.
Stretching the vertical direction by two or by $\sqrt2$ leaves
the metric unchanged on $E$, but not on the full plane. In
coefficient bases the two stretched Gram matrices are
$\mathrm{diag}(1,4)$ and $\mathrm{diag}(1,2)$. Their determinants
give the squares of the covolume ratios. The corresponding
dual Gram matrices have vertical entries $1/4$ and $1/2$,
not $4$ and $2$.

    >>> from lattice_filtration_equations.gaussian_subspace import deformation_witness, mass_comparisons
    >>> tangent, stretch, soft = deformation_witness()
    >>> tangent, stretch[:2], soft[:2]
    (('e0',), (True, False), (True, False))
    >>> tuple(map(str, stretch[2:])), tuple(map(str, soft[2:]))
    (('4', '1/4'), ('2', '1/2'))

The graph uses frozen stars for both coordinate-to-metric
incidences. With stars `P_t = O * (C(e0) * C(metric:0)) * O`
and `P_n` for the normal, compute `(P_t + P_n) - P_n`.
The residual determines which coordinate column to retain and
the typed pullback then proves the restriction is isometric.
Full metric equality fails in both cases. Support alone cannot
verify the correct dual deformation: the two reciprocals and
their incorrect unreversed values all occupy the same position.

For an exact mass comparison choose
$q=e^{-\pi/s^2}=3/4$, and write $F(q)$ for the centered rank-one
mass. The event has probability $1/F(q)$ since the tangent
factor cancels. The ratios for a hard stretch by two and for
the soft quadratic majorant are $F(q^4)/F(q)$ and $F(q^2)/F(q)$.
The certified rational bounds from XLVII put them in strictly
increasing order, with the last already below $3/4$:

    >>> mass_comparisons()
    (True, True, True)

The A.7 hypothesis holds on this example:
$\log(4/3)\lt 1/3$ and $\pi\gt 3$ give $\sqrt{2\pi}s\gt \sqrt{54}\gt 7$,
while $\sqrt 2+5\lt 7$ and the first dual minimum is one. The example
compares masses, without generating samples.

## A.6(b): stretch the direction normal to the subspace

Let $E$ be a proper real linear subspace of the span of $L$, and
pick a unit vector $u$ perpendicular to $E$. Define $T$ to act
as the identity on $u^\perp$ and double the component along $u$.
It fixes $E$ and is invertible and self-adjoint. For the centered
law at width $s$, the unnormalized mass of the event $L\cap E$
is no greater than the full mass of $TL$: each point in the
event is its own image with unchanged weight, and the other
weights in $TL$ are nonnegative.

The covolume of $TL$ is $2\det L$ and its dual equals $T^{-1}L^*$.
All vectors satisfy $\lVert T^{-1}v\rVert\ge\lVert v\rVert/2$.
Apply centered Poisson and compare weights at reciprocal
width to get

$$
\rho_s(L\cap E)\le\rho_s(TL)
\le \frac{s^m}{2\det L}\rho_{2/s}(L^*).
$$

Since $\rho_s(L)\ge s^m/\det L$, division gives the printed
bound $\Pr(y\in E)\le\frac12\rho_{2/s}(L^*)$. This is an upper
bound, not an asserted probability formula; it can exceed one.

## A.7: keep the exact stretched form in the dual

Let $M$ have rank $r\ge1$, let $\varsigma\gt 0$, and assume

$$
\sqrt{2\pi}\varsigma\lambda_1(M^*)\ge\sqrt r+5.
$$

Choose a unit normal $e$ to the given proper subspace $E$.
Let $B$ contract along $e$ by $1/\sqrt2$ and fix $e^\perp$.
The indicator of $E$ is pointwise at most
$e^{-\pi\langle y,e\rangle^2/\varsigma^2}$: this factor is one
on $E$ and positive off it. The identity
$\lVert B^{-1}y\rVert^2=\lVert y\rVert^2+\langle y,e\rangle^2$
makes the expectation of the majorant exactly
$\rho_\varsigma(B^{-1}M)/\rho_\varsigma(M)$.
The dual of $B^{-1}M$ is $BM^*$, and its covolume is
$\sqrt2\det M$. Poisson on the numerator and the zero-term
lower bound on the denominator give

$$
\Pr(y\in E)
\le\frac{1+\rho_{S'}(M^*\setminus\lbrace0\rbrace)}{\sqrt2},
\qquad S'(z,z)=\varsigma^2\lVert Bz\rVert^2.
$$

Here $\rho_{S'}$ is mass with positive definite weighting
form, as in [XLIX](gaussian-envelopes-translation.md).
Relative to the original inner product on the dual space,
the inverse-form eigenvalues are $2/\varsigma^2$ along $e$
and $1/\varsigma^2$ elsewhere. Their trace is
$(r+1)/\varsigma^2$ and the largest is $2/\varsigma^2$.
With $x=4$, the left side in A.5 is
$(\sqrt{r+1}+4)/\varsigma\le(\sqrt r+5)/\varsigma$.
Thus A.5 at $\lambda_0=\lambda_1(M^*)$ bounds the nonzero mass
by $2e^{-4}$, and the probability by $(1+2e^{-4})/\sqrt2\lt 3/4$.
An exact scalar check: the first six terms of the exponential
series give $e^4\gt 40$, and $\sqrt2\gt 7/5$ by squaring, so the
ratio is less than $(1+1/20)/(7/5)=3/4$.

## Source concordance and what is checked

Source: [Paper 1](source-proof-index.md), printed pp. 249–250.
The two printed proofs fix the same subspace but use different
factors in the normal direction. A.6(b) loosens the dual form to
an isotropic envelope. A.7 keeps the one-direction change,
computes its trace and norm, and uses A.5 to control the rest.
Neither proof can use support equality in place of metric equality.

In upstream Lean, `latticeLaw_subspace_le` and
`latticeGaussian_subspace_le_of_dual` transport the law to a
coordinate basis. The wrappers `proper_space` and `subspace`
in `QL/P01/Part1/Tools/Masses.lean` use these results.
The general hyperplane majorant in `QL/Gauss/Form/Hyperplane.lean`
is specialized by `formLaw_subspace_le` at metric factor four
and by `formLaw_subspace_le_of_dual` at metric factor two.
The latter reuses `formMass_sub_one_le` exactly at the stage
where the paper invokes A.5. The common Lean majorant is a
more general formulation; the direct geometric argument
above follows the printed proof rather than introducing an
affine hyperplane or arbitrary normal multiplier.

Local Lean treats the underlying event-majorant comparison in
finite integer units: the weighted event need not equal the
weighted majorant, but its sum is no larger. It assumes
pointwise order and does not model real weights, convergence,
metric deformation, or Poisson. The finite Python example checks
both integral coefficient-frame pullbacks; it is not the analytic bound.
