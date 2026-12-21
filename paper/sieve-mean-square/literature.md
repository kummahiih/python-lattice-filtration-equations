# From walker origins to the critical-line mean square

[Published article, v2](https://certxiv.org/abs/certxiv:2612.00135v2) · [Earlier edition](https://certxiv.org/abs/certxiv:2612.00135v1) · [Worked chapter](../../doc/sieve-mean-square.md) · [Local PDF](sieve-mean-square.pdf)

## Which part of the construction is being claimed?

| Starting point | What changes here |
| --- | --- |
| [Earlier sieve reconstruction paper](https://certxiv.org/abs/certxiv:2612.00128v3) | There the walks sample a graph after pruning and meeting locations reveal the pruning stage. Here the walk stays on the original graph. The sieve classifies a selected set of steps into each odd arrival. |
| [Chapter CXCII, §§2 and 4](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md) | That chapter already has the two-walker subtraction, the positive unpaired-origin event and the limiting root transform. Section 2.1 extends the score characterization to any fixed number of walkers. Section 5.1 controls the error of a finite histogram uniformly in frequency. |
| Classical step functions and transforms | The sieve experiment produces their coefficients from survival reports. Sections 3–4 control both signals on the same finite window, including their mixed integral. |
| Classical mean square and fractional-part autocorrelation | Sections 6–8 give a crossing argument and a quantitative smoothing lemma that recover the known precision. |

The product of signs is the ordinary parity function, as in Ryan
O’Donnell, [*Analysis of Boolean Functions*, §1.3](https://arxiv.org/abs/2105.10386).
The question here is what forces that score. With fixed symmetric scores,
one point for a single origin and bounded totals over ordered histories,
the odd sieve rows give a polynomial constant on an entire line.
Homogeneity determines its coefficients. This characterizes the score
once the origin filter is chosen. It gives no uniqueness claim for the filter
itself and no claim of historical priority for parity.

## What the first prime contributes

The [ordered sieve](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c61d90d3c3b60db499ae761cc02ddc3a94c544a4/doc/sieve-family.md) lets the first prime claim
the even targets of a divisibility graph. Consider a stationary walker
arriving at an odd row of the original graph. Among the selected origins,
the hub comes first, followed by successive multiples of the row label.
For instance, on arrival at 9 we include 1 and the larger multiples
of 9, and exclude the proper-divisor origin 3. The first pruning step
keeps and deletes the selected possibilities alternately.
The unconditional joint probabilities in the root identity include the event of
arrival at the specified label. Independence gives the square of each
single-walker probability, so taking the two nonnegative roots and
subtracting recovers the imbalance in units of one edge. The excess
of agreements over disagreements also counts its square. Dropping
the hub reverses which list lengths have a nonzero imbalance.

This explains why the binary function b, the parity of the integer part,
appears here. There is a precise precedent for the function itself.
H. Bellemare, Y. Langlois and T. Ransford introduce a family of step
functions in [A positivity conjecture related to the Riemann zeta
function](https://doi.org/10.1080/00029890.2019.1651165), *American
Mathematical Monthly* 126 (2019), 891–904. Their [equation (1), p. 1](https://arxiv.org/pdf/2011.02847#page=1)
defines, for $0\lt x\le 1$,

```math
f_k(x)=\frac{1}{k}\left\lfloor\frac{1}{x}\right\rfloor-
\left\lfloor\frac{1}{kx}\right\rfloor.
```

Consequently $b(y)=2f_2(1/y)$ for $y\ge 1$. For $0\lt y\lt 1$ the bit
is zero. Their [Lemma 5, equation (3), p. 3](https://arxiv.org/pdf/2011.02847#page=3)
gives the Mellin integral of $f_k$. With $\Re s\gt 0$ the specialization
and the substitution $x=1/y$ give

```math
\int_0^\infty b(y)y^{-s-1} dy
=2\int_0^1 f_2(x)x^{s-1} dx
=2\left(\frac12-2^{-s}\right)\frac{\zeta(s)}{s}.
```

At $s=1$ the right side is interpreted by continuity and equals
$\log 2$. The factor of two fixes the normalization of the bit
obtained from the walker reports.

Reading the same bit at successively doubled cutoffs recovers the binary
digits of the fractional part. In logarithmic coordinates, weighting
by the inverse square root of the scale gives a sawtooth with
exponentially shrinking teeth. B. van der Pol
already used this signal to investigate zeros in [An electro-mechanical
investigation of the Riemann zeta function in the critical
strip](https://doi.org/10.1090/S0002-9904-1947-08920-5), *Bulletin of
the AMS* 53 (1947), 976–981, equations (9)–(11). Its Fourier transform
is minus zeta divided by its argument on the critical line. A zero
therefore records cancellation across scales. At any fixed graph size
a particular pair of walkers can still meet with positive probability.

### Which probability supplies the square root?

The histogram construction asks a second question. Condition on a
meeting in which both walkers use the origin left over after pairing
each deleted origin with its predecessor. The remaining labels have
equal probability, since each eligible ordered pair has the same
stationary mass. Smoothing each label over one odd-label cell in the
arrival ratio and changing to negative log ratio gives a limiting
density $p(u)=e^{-u}b(e^u)/\log 2$. Its normalization is the integral
above at $s=1$. Since $b^2=b$, its nonnegative square root is
$h_b(u)/\sqrt{\log 2}$. The finite histogram approximation uses
the locations of the jumps at reciprocal integers. The square root
supplies the half exponent and the Fourier transform supplies the phase.

This conditional law concerns the arrival label. The spectral density
in the comparison with Pitman below concerns frequency. The two
probability spaces have different roles.

## What was known about the cusp

The key quantity is the squared distance between the sawtooth and its
translate. It equals twice the loss of autocorrelation. L. Báez-Duarte,
M. Balazard, B. Landreau and É. Saias studied the corresponding integral
of two fractional parts against inverse-square weight in [Étude de
l’autocorrélation multiplicative de la fonction « partie fractionnaire
»](https://doi.org/10.1007/s11139-005-0834-4), *Ramanujan Journal* 9
(2005), 215–240. For

```math
A(\lambda)=\int_0^\infty \lbrace y\rbrace\lbrace\lambda y\rbrace\frac{dy}{y^2},
\qquad A_0=A(1)=\log(2\pi)-\gamma,
```

their journal article gives the leading cusp at every positive rational
in equation (2), p. 217. At one this reads
$A(1+d)-A_0\sim \tfrac12|d|\log|d|$ as $d\to 0$.

The authors' [detailed calculations from 2003](https://arxiv.org/pdf/math/0306251#page=38)
give the Mellin transform and the value at one in Propositions 86–87,
p. 38. [Proposition 98, p. 44](https://arxiv.org/pdf/math/0306251#page=44)
of that document gives the finer expansion. Set $p=q=1$ in the
proposition and take $t=d\gt 0$. Both cotangent sums $V(1,1)$ are
empty. Combining the two linear terms gives

```math
A(1+d)=A_0+\tfrac12d\log d+(A_0-\tfrac12)d
-\tfrac14 d^2+O(d^3).
```

To compare with the manuscript, let $r=|a|$ and $d=e^r-1$. The log
translation of the weighted fractional part gives exactly

```math
D(a)=2A_0-2e^{-r/2}A(1+d).
```

Here $e^{-r/2}d=2\sinh(r/2)=r+r^3/24+O(r^5)$ and
$\log d=\log r+r/2+O(r^2)$. Substitution yields

```math
D(a)=r\big(\log(1/r)+1-A_0\big)
+(1-A_0/4)r^2+\frac{r^3}{24}\log(1/r)+O(r^3).
```

Thus the $O(d^3)$ remainder in Proposition 98 is consistent with the
$O(r^3\log(2/r))$ remainder used after the quadratic term in the paper.
The logarithm in that error comes from changing variables in the
leading term. The calculation in Sections 6 and 7 derives the needed
precision independently by counting crossings.

Why work through this special case again? It lets us identify the
source of each term. For a small positive relative dilation d, stop
at the integer K obtained by rounding the reciprocal of d down. Every
crossed integer up to K contributes a reciprocal to the harmonic sum.
On rescaling the remainder, its lower endpoint is ε = dK. Retaining
this endpoint tracks the effect of rounding. The mean part of the tail
gives a constant evaluated by Stirling’s formula. The oscillating part
has two closely spaced frequencies. At integer endpoints the periodic
second Bernoulli polynomial takes the same value for both frequencies.
Their first boundary terms consequently cancel to an extra order. At
ε the arguments differ by nearly one period, which gives the same
order of accuracy. This estimate matters when removing a smooth cutoff.

## From local behaviour to a sharp integral

G. H. Hardy and J. E. Littlewood proved the leading term T log T in
[Contributions to the theory of the Riemann zeta-function and the theory
of the distribution of primes](https://doi.org/10.1007/BF02422942),
*Acta Mathematica* 41 (1916), 119–196, §§2.41–2.44. Their
argument passes from an exponentially weighted integral to a sharp
limit using positivity and Lemma 2.413. E. C. Titchmarsh gives a
different proof using the approximate functional equation in [The
Theory of the Riemann Zeta-Function](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf#page=75),
second edition, revised by D. R. Heath-Brown (1986), Theorem 7.3,
pp. 141–142. Sections 7.12–7.14 develop the exponentially weighted
approach using Mellin inversion and Parseval’s formula.

### A separate route to the leading term

One can also use a theorem on tails of probability distributions.
This comparison is independent of the two-term proof in Section 8.
Write $h=h_f$ for the weighted fractional-part signal. By Plancherel,
the even density and the real part of its characteristic function are

```math
\rho(t)=\frac{|\widehat h(t)|^2}{2\pi A_0},
\qquad
U(a)=\int_{\mathbb R}\cos(at)\rho(t) dt=1-\frac{D(a)}{2A_0}.
```

E. J. G. Pitman, [*Journal of the Australian Mathematical Society* 8
(1968), 423–443](https://doi.org/10.1017/S1446788700006121), defines
the two-sided tail $H$ and $U$ on p. 424, and the constant $S(m)$
on pp. 427–428. His [Theorem 5, p. 432](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/592DE975E6EE722FE43F4DD12D8E0AB1/S1446788700006121a.pdf/on-the-behaviour-of-the-characteristic-function-of-a-probability-distribution-in-the-neighbourhood-of-the-origin.pdf#page=10)
assumes that $1-U(a)$ varies regularly at zero with index $0\le m\lt 2$
for the tail conclusion used here. Since
$1-U(a)\sim a\log(1/a)/(2A_0)$ as $a\downarrow0$, the ratio
$(1-U(ca))/(1-U(a))$ tends to $c$ for every $c\gt 0$. This gives
$m=1$, for which $S(1)=\pi/2$. The theorem gives

```math
H(T)=\int_{|t|\gt T}\rho(t) dt
\sim \frac{1-U(1/T)}{S(1)}
\sim \frac{\log T}{\pi A_0 T}.
```

By symmetry each one-sided probability is half the two-sided tail. Removing the
normalization gives the one-sided estimate

```math
R(T)=\int_T^\infty \frac{|\zeta(1/2+it)|^2}{t^2+1/4} dt
=\pi A_0 H(T)\sim\frac{\log T}{T}.
```

Integration by parts gives
$\int_0^T t^2|\widehat h(t)|^2 dt=2\int_0^T tR(t) dt-T^2R(T)$,
whose leading term is $T\log T$. Restoring
$\tfrac14\int_0^T|\widehat h(t)|^2 dt$ costs only $O(1)$.
This argument alone leaves the coefficient of the linear term
undetermined.

### Recovering the linear term

For that coefficient the chapter compares the cusp with the exact
cosine integral for the signed function $G(t)=\log|t|+2\gamma-\log(2\pi)$.
The comparison function is negative near zero. Integrating $G$ from zero up
to T gives T log T plus a linear term with coefficient 2γ − 1 − log(2π),
where γ is Euler’s constant. Convolving the indicators of a slightly
shorter and a slightly longer interval with the same nonnegative
mollifier gives lower and upper bounds on the sharp indicator. These
inequalities survive integration against the nonnegative spectrum
$t^2|\widehat h(t)|^2$. Integrating twice by parts controls the
quadratic correction independently of the transition width. A transition of width √T in height balances the
remaining Fourier error against the cost of the two boundary strips.
The resulting error O(√T log T) matches the classical bound of
A. E. Ingham, [Mean-value theorems in the theory of the Riemann
zeta-function](https://doi.org/10.1112/plms/s2-27.1.273), *Proceedings
of the London Mathematical Society* (2) 27 (1928), 273–300, Theorem A′,
p. 294. M. Balazard and B. Martin [use this bound](https://arxiv.org/pdf/1305.4395#page=52)
in the opposite direction, as an input to their analysis of Wilton’s
function, Proposition 43.

F. V. Atkinson’s [The mean-value of the Riemann zeta
function](https://doi.org/10.1007/BF02395027), *Acta Mathematica* 81
(1949), pp. 353–354, credits Littlewood with the linear term and records
Titchmarsh’s subsequent improvement on Ingham’s exponent. Atkinson’s
theorem resolves the remainder into two oscillatory divisor sums up to
a smaller error. The present argument sacrifices that information when
it bounds the tail in absolute value.

## What survives at finite graph size

The finite calculation keeps every odd non-hub label below twice X on
the same interval from zero up to, but excluding, log 2. The scale runs
from X to twice X. Each row samples the signal at the scale divided by
its label and divides the result by the square root of X/2. The
calculation integrates the sum of the individual Fourier energies,
weighted by frequency squared, directly from zero to T. For a complex
linear combination of b and the fractional part with coefficients
α and β, the leading term is (|α|² + |β|²) T log min(X,T). The error is bounded by a
constant times (|α|² + |β|²) T, uniformly in both cutoffs.

The relevant comparison is H. L. Montgomery and R. C. Vaughan,
[Hilbert’s inequality](https://doi.org/10.1112/jlms/s2-8.1.73),
*Journal of the London Mathematical Society* (2) 8 (1974), 73–82.
[Corollaries 2 and 3](https://personal.science.psu.edu/rcv4/personal/Publications/s2-8-1-73.pdf#page=2)
give mean squares for separated frequencies and Dirichlet polynomials.
Equations (1.13)–(1.14) already recover the leading zeta moment with
error O(T). Here the separation estimate applies within each row
whose scale divided by its label at the left endpoint is at most T.
On the remaining rows Plancherel bounds the energy per row by a constant
times T² and there are at most X/T such rows. Together
these estimates explain why the logarithm stops at the smaller cutoff.

The two functions jump at the same integers, but only the parity jumps
alternate in sign. Their mixed diagonal consequently stays bounded per
row, leaving a mixed contribution O(T) after the other errors are
included. Each row is squared before summation. The continuum
calculation squares a single transform after summing amplitudes across
scales. The common leading growth alone gives no convergence of one
spectral measure to the other. The two diagonal sums share the
logarithm because they count the same jumps. This agreement explains why the leading energy alone
cannot identify any individual zeta zero. The contribution examined
here is the derivation from the sieve and the comparison of the two
observables on a common finite interval. The sources reviewed do not
establish priority for this combination of arguments.
