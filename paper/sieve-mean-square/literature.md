# From walker origins to the critical-line mean square

## What the first prime contributes

The [ordered sieve](../../doc/sieve-family.md) lets the first prime claim
the even targets of a divisibility graph. Consider a stationary walker
arriving at an odd row of the original graph. Among the selected origins,
the hub comes first, followed by successive multiples of the row label.
The first pruning step keeps and deletes these possibilities alternately.
For two independent arrivals, the excess of agreeing over disagreeing
reports counts the square of the imbalance. Taking its nonnegative root
recovers the imbalance because the hub starts the list with a retained
edge. Dropping that edge reverses which list lengths have an excess.

This explains why the binary function b, the parity of the integer part,
appears here. There is a precise precedent for the function itself.
H. Bellemare, Y. Langlois and T. Ransford introduce a family of step
functions in [A positivity conjecture related to the Riemann zeta
function](https://doi.org/10.1080/00029890.2019.1651165), *American
Mathematical Monthly* 126 (2019), 891–904. Under reciprocal change of
variable, b is twice their function indexed by two. Their [equation (1) and
Lemma 5, equation (3)](https://arxiv.org/pdf/2011.02847) give the
definition and Mellin transform. The sieve supplies a way to measure
that function using the origin reports.

Reading the same bit at successively doubled cutoffs recovers the binary
digits of the fractional part. In logarithmic coordinates, weighting
by the inverse square root of the scale gives a sawtooth with
exponentially shrinking teeth. B. van der Pol
already used this signal to investigate zeros in [An electro-mechanical
investigation of the Riemann zeta function in the critical
strip](https://doi.org/10.1090/S0002-9904-1947-08920-5), *Bulletin of
the AMS* 53 (1947), 976–981, equations (9)–(11). Its Fourier transform
is minus zeta divided by its argument on the critical line. A zero
therefore records cancellation across scales. Individual rows can still have positive meeting probabilities at
such a frequency.

## What was known about the cusp

The key quantity is the squared distance between the sawtooth and its
translate. It equals twice the loss of autocorrelation. L. Báez-Duarte,
M. Balazard, B. Landreau and É. Saias studied the corresponding integral
of two fractional parts against inverse-square weight in [Étude de
l’autocorrélation multiplicative de la fonction « partie fractionnaire
»](https://doi.org/10.1007/s11139-005-0834-4), *Ramanujan Journal* 9
(2005), 215–240. Their [detailed calculations](https://arxiv.org/pdf/math/0306251)
give the Mellin transform and value at one in Propositions 84–87,
pp. 36–38. Proposition 98, p. 44, gives a local expansion at every
positive rational dilation. Taking numerator and denominator both equal
to one and including the square-root dilation factor yields the cusp
used here, including its quadratic correction. The proposition numbers
refer to the detailed calculations.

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

There is a direct probabilistic comparison. Normalize the squared
Fourier modulus to a probability density. Its characteristic function
is the autocorrelation divided by its value at zero. E. J. G. Pitman’s
[Theorem 5](https://doi.org/10.1017/S1446788700006121), *Journal of the
Australian Mathematical Society* 8 (1968), p. 432, converts the leading
cusp into a tail asymptotic. With index one, his constant is π/2.
Removing the normalization gives a one-sided integral of squared zeta
weighted by the reciprocal of a quarter plus height squared, from T to
infinity, asymptotic to log T divided by T. Partial integration then
recovers the leading mean square. This argument alone leaves the
coefficient of the linear term undetermined.

For that coefficient the chapter compares the cusp with the exact
cosine integral for a logarithmic density. Integrating the density up
to T gives T log T plus a linear term with coefficient 2γ − 1 − log(2π),
where γ is Euler’s constant. Convolving a slightly shorter and a
slightly longer interval with the same nonnegative mollifier gives
lower and upper bounds. Integrating twice by parts controls the quadratic correction independently of the
transition width. A transition of width √T in height balances the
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
included. The two diagonal sums share the logarithm because they count
the same jumps. This agreement explains why the leading energy alone
cannot identify any individual zeta zero. The contribution examined
here is the derivation from the sieve and the comparison of the two
observables on a common finite interval. The sources reviewed do not
establish priority for this combination of arguments.
