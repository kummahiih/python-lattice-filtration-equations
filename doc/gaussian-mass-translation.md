# XLVII. Gaussian mass, duality, and width (Lemma A.2(a,c))

On the integer line choose a width $s$ for which $e^{-\pi/s^2}=1/16$.
At the origin the first shell has one point, and the next shell two.
At a half-integer shift even the first shell has two points, but it
has smaller weight per point. Exact bounds settle the comparison
without computing $s$ or numerically approximating $\pi$.

    >>> from lattice_filtration_equations.gaussian_mass import comparisons
    >>> comparisons()
    (True, True, True, True)

In order: the half-shifted mass is smaller, doubling the width
increases ordinary mass, it decreases mass divided by width, and
counting the origin twice gives a sum beyond the certified centered
interval. The first three comparisons concern full infinite masses,
not just partial sums.

## Category equations: what they calculate

Write $S$ for the root-to-shell graph, $M$ for the union of shell-to-member stars,
and freeze them separately with literal `O` on both sides. The computed residual
is `(S + M) - S`; compare it with `M` including both interfaces.
The finite shell example builds a frozen category multigraph with a
root, one weighted vertex per retained shell, and one outgoing
member edge per point in that shell. An anchored subtraction of
the root-and-shell skeleton leaves the membership edges. Their
sources give the shell multiplicities. This is a relative graph
deduction: keeping the weighted shell endpoints is necessary to
read each residual edge's contribution. No equality of lattices,
weights, or Gaussian sums follows from graph equality alone.

For a centered rank-one lattice write $q=e^{-\pi/s^2}$; the shell
terms are $1,2q^{1^2},2q^{2^2},\ldots$. For the half shift write the
terms as $2r^{(2n+1)^2}$ for $n\ge0$, with $r=q^{1/4}$. At width
$2s$ the centered base is $r=1/2$. For the centered omitted shells,
the ratio of successive terms is $q^{2n+1}$, decreasing with $n$.
For half-shifted shells it is $r^{8n+8}$, also decreasing. Bound
the tail by its first term divided by one minus its first ratio.
The executable example uses rational intervals with these endpoints.

## Source and derivation

Source: [Paper 1](source-proof-index.md), Appendix A.2, Lemma A.2(a,c), printed p. 248.
Let $L$ be a full lattice in its Euclidean span of dimension $m$,
$c$ belong to that span, and $s\gt 0$. Write $\rho_s(x)=e^{-\pi
\|x\|^2/s^2}$ and sum this weight over a discrete set to get its
mass. The dual $L^*$ is taken in the same span. In dimension zero
the only coset has mass one and both conclusions are identities.

**(a) Poisson and its bounds.** Periodize $\rho_s$ by summing
$\rho_s(x+v)$ over $v\in L$. Integrating the periodization against
a dual character over a fundamental region unfolds to the
Euclidean Fourier integral divided by $\det L$. The Gaussian
Fourier transform gives $s^m\rho_{1/s}(y)$ at frequency $y$.
Poisson summation for the Gaussian (a Schwartz function) identifies
the periodization with the resulting absolutely convergent
Fourier series. Evaluating at $c$ gives

$$
\rho_s(L+c)=\frac{s^m}{\det L}\sum_{y\in L^*}\rho_{1/s}(y)e^{2\pi i\langle y,c\rangle}.
$$

With $P=s^m/\det L$ and $\delta=\sum_{y\in L^*,y\ne0}
\rho_{1/s}(y)$, the centered mass is exactly $P(1+\delta)$.
The constant frequency contributes $P$. The real part of each
other phase is at most one and at least minus one; conjugate
frequencies pair, so the complete sum is real. Hence

$$
\frac{1-\delta}{1+\delta}\rho_s(L)\ \le\ \rho_s(L+c)\ \le\ \rho_s(L),\qquad \rho_s(L)\ge P .
$$

This lower bound is valid but gives no positive information when
$\delta\ge1$. There is no assumption that the phase is positive
term by term.

**(c) The two width monotonicities.** For $s\le t$ each primal
weight at width $s$ is at most its weight at width $t$. Sum the
inequality to obtain $\rho_s(L)\le\rho_t(L)$. At the center,
divide the Poisson formula by $s^m$. The result is the dual mass
at width $1/s$ divided by the fixed covolume $\det L$. Inversion
reverses the order on positive widths, so $\rho_s(L)/s^m$ is
nonincreasing. This is about centered mass; we have not inferred
normalized monotonicity on arbitrary shifted cosets.

## Concordance and scope

The paper invokes Poisson, takes the zero frequency apart from
the rest to obtain the coset bounds, and uses the centered Poisson
formula to transfer the ordinary width comparison to the reciprocal
scale. The periodization paragraph makes the analytic dependency
explicit; it is not a new category-equation proof of Poisson.
The companion upstream Lean covers the Gaussian form identity and
mass monotonicities in `Lattice/Gauss/Mass/Basic.lean`. The proof
passes to coordinates in a basis and applies `formMass_poisson`
in `Gauss/Form/Basic.lean`, using `formMass_neg` to match the shift
convention. The width proof invokes reciprocal-width antitonicity
and positive covolume. Here the local
Lean slice checks only the additive order consequence after
bounding the nonconstant-frequency remainder. Part (b) is a
separate quadratic-form estimate, not used by XLV's application;
it is translated separately in [XLVIII](gaussian-tilt-translation.md).

Compared with the ordinary proof, the graph residual gives a
reusable finite check against duplicating or losing shell members.
Ordinary analytic notation remains clearer for reciprocal width,
convergence, and Fourier phases. A graph encoding of the entire
infinite sum would add work without supplying those analytic
obligations.
