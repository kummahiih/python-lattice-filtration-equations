# XLVIII. Gaussian tilts without changing the proof obligations

On the integer plane, let $A=\mathrm{diag}(1,3)$. At $u=1/6$,
the two coefficients of $I-uA$ are $5/6$ and $1/2$. Both still
give decay. At $u=1/3$, the second one is zero; on the second
coordinate axis the reweighted Gaussian on this lattice then
has weight one at every integer point. Its sum diverges.
The strict cutoff on $u$ matters.

    >>> from lattice_filtration_equations.gaussian_tilt import diagonal_witness, square_witness
    >>> coefficients, det_squared, exponent, x, critical_support = diagonal_witness()
    >>> tuple(map(str, coefficients)), str(det_squared), str(exponent), str(x)
    (('5/6', '1/2'), '12/5', '-2/3', '2/3')
    >>> critical_support
    ('e1',)

Here the category equation is the difference of the frozen
coordinate-to-term graph and its maximal-eigenvalue part.
With $P_i$ represented by `O * (C(e_i) * C(q_i)) * O`, the example
computes `((P_1 + P_2) - P_2)` and checks contextual equality with
`P_1`.
The residual tells which coordinate incidence survives at the
critical tilt, checked with its interfaces. Selection of the
maximal mask uses exact arithmetic. Neither the eigenvalue
inequality nor divergence is proved by subtracting graphs.
For the diagonal input, simply checking the two coefficients
is shorter; the reusable graph step is slicing a supplied frame
by a mask, as with the shell membership graph in XLVII.

For the other calculation choose dimensionless
$w=(1/2,-1/4)$ and $z=(3/2,-1/2)$. The exponent polynomials agree
exactly after translation by $z-w$, but changing its sign
gives the wrong result:

    >>> tuple(map(str, square_witness()))
    ('-3/4', '-3/4', '-17/4')

This identity is clearer as ordinary arithmetic. The example
does not draw samples or approximate either infinite Gaussian mass.

## Quadratic tilt: Lemma A.2(b)

Use the notation of XLVII. If $y$ has the Gaussian law on $L$ with
center $c$, put $z=y-c$. Its weights on $L-c$ are proportional to
$\rho_s(z)$; the normalization is $\rho_s(L-c)\gt 0$. Let $A$ be
nonzero, self-adjoint and positive semidefinite on the span of $L$,
and put $a=\lVert A\rVert\gt 0$, $\tau=\mathrm{Tr} A\gt 0$.
For $0\le u\lt 1/a$ set $T=(I-uA)^{-1/2}$. The spectral theorem gives
$T\ge I$ and the pointwise identity

$$
\rho_s(z)e^{\pi u\langle z,Az\rangle/s^2}=\rho_s(T^{-1}z).
$$

Thus the numerator of the exponential moment is the mass of
$T^{-1}(L-c)$. By A.2(a) this is at most the unshifted mass of
$T^{-1}L$. Its dual is $TL^*$ by self-adjointness, and its covolume
is $\det(L)/\det(T)$. Each dual Gaussian weight at $Ty$ is no
larger than at $y$, since $T\ge I$. Applying centered Poisson
again bounds the tilted numerator by $\det(T)\rho_s(L)$.

For the eigenvalues $a_i$ of $A$ we have

$$
\log\det T = -\frac12\sum_i\log(1-ua_i)
  \le \frac{u\tau}{2(1-ua)}.
$$

Indeed $-\log(1-t)$ is the integral of $1/(1-r)$ over $[0,t]$,
at most $t/(1-t)$; then $a_i\le a$. Take $p=\sqrt{\tau}$,
$q=\sqrt{2xa}$, $\theta=p+q$ with $x\gt 0$. At the threshold
$s^2\theta^2/(2\pi)$, Markov gives the centered/coset mass ratio
times the exponential of $u\tau/[2(1-ua)]-u\theta^2/2$.
Choosing $u=q/(a\theta)$ makes $1-ua=p/\theta\gt 0$; the exponent is
$u(p\theta-\theta^2)/2=-q^2/(2a)=-x$. In full, the bound is

$$
\Pr\left(\langle z,Az\rangle\ge\frac{s^2\theta^2}{2\pi}\right)\le e^{-x}\frac{\rho_s(L)}{\rho_s(L-c)}.
$$

At $x=0$, the probability
is at most one, already bounded by the mass ratio by A.2(a).

**Remark A.3.** Replacing $\theta^2$ by $2(p^2+q^2)$
increases the threshold and can only shrink the event.
For $A(z)=\langle v,z\rangle v$ with $v\ne0$, its only nonzero
eigenvalue is $\lVert v\rVert^2$, hence both trace and norm equal
that value. The case $v=0$ is not a use of the nonzero-operator
lemma.

## Linear tilt: Lemma A.4

Let $v$ be in the span and put $w=s^2v/(2\pi)$. Expanding both
squares at each $z$ gives

$$
-\pi\lVert z\rVert^2/s^2+\langle v,z\rangle
=-\pi\lVert z-w\rVert^2/s^2+\pi\lVert w\rVert^2/s^2.
$$

The translated set is $L-c-w$, and shifting its summation index
does not change its absolute convergence. Factoring out the
constant gives the exact moment

$$
e^{s^2\lVert v\rVert^2/(4\pi)}
\frac{\rho_s(L-c-w)}{\rho_s(L-c)}.
$$

A.2(a) bounds the numerator by the centered mass $\rho_s(L)$.
It gives no license to replace the denominator by centered mass
when $c$ is arbitrary. This is completion of the square and a
mass comparison, not a way to generate random vectors.

## Source concordance and obligations

Source: [Paper 1](source-proof-index.md), Appendix A.2, printed p. 248.
The preceding [mass chapter](gaussian-mass-translation.md) supplies
the centered and shifted Poisson bounds. Writing the logarithmic
inequality as an integral merely explains the scalar inequality
used by the paper; the quadratic argument and choice of $u$ are
unchanged.

| Printed step | Where the same work occurs in upstream Lean |
| --- | --- |
| A.2(b): tilt a Gaussian, compare the mass, and use Markov | The lattice wrapper calls `latticeLaw_quad_tail`. In a basis with positive definite form $S$ and positive semidefinite form $B$, `quad_tail_aux` in `QL/Gauss/Form/Tail.lean` handles $S-uB$. It proves positivity using simultaneous diagonalization, bounds the determinant and combines a form mass comparison with Markov. |
| A.2(b): optimize the scalar exponent | `formLaw_quad_tail` chooses $u=q/(a\theta)$ and checks the exponent. It also covers a zero trace bound in its more general form setting; the source's nonzero positive operator has positive trace. |
| Remark A.3: raise the threshold; specialize to rank one | `formLaw_quad_tail_weak` raises the cutoff and invokes event monotonicity. `latticeGaussian_inner_tail` transports the rank-one instance. |
| A.4: complete the square and compare the shifted mass | `latticeLaw_ex_exp` invokes `hasSum_cosetLaw_exp` and uses centered domination. The exact translated mass is present before the inequality. |

Locally, Lean composes threshold order with an antitone tail
functional and an existing upper bound. This models the weakening
in A.3 in integer cutoff units; it supplies neither the comparison
of real square-root thresholds nor a probability or Fourier proof.
The category computation above instead checks a concrete support
boundary with exact coefficients supplied separately. Both checks
are narrower than the printed analytic estimates.
