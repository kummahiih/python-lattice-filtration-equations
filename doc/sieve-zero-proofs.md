# CXCII companion — What can three sieve coefficients prove about zeta zeros?

[Walker amplitudes](sieve-amplitudes.md) · [Ordered pruning](sieve-family.md) · [Exact certificate](../src/lattice_filtration_equations/sieve_zero_certificate.py) · [Tests](../tests/test_sieve_zero_certificate.py) · [Lean scope](../lean/README.md#cxcii--walker-amplitudes)

The same three integer coefficients give two short arguments. With signs
$1,2,1$ a squared length rules out a zero anywhere on $\Re s=1$. With
signs $1,-2,1$ a second difference gives a smooth integral. A bound on
its curvature and two finite estimates isolate **one simple zero** on
$\Re s=1/2$ with $14.125\lt\Im s\lt14.145$.

Both conclusions are known. The point here is to see how they follow
from the walk and which extra information each argument needs. The disk
proof counts no zeros outside the disk. In particular it neither establishes
that this is the lowest zero nor proves the Riemann hypothesis.

For a derivation starting with the actual retained and deleted origins,
see the [binary report and scale comparison](sieve-origin-spectrum.md).
Its final section recovers the triangles below by integrating the
difference of the first-prime residual at two scales.

## From meeting probabilities to a question about cancellation

On the unpruned divisibility graph let $q_n$ be the limiting conditional
probability of location $n$ given agreement of two independent stationary
walkers at a fixed instant. The common-tail Gram has diagonal $d_n^2$.
[Sections 1–3 of the chapter](sieve-amplitudes.md) give

```math
r_n=\sqrt{q_n/q_1}=\lim_{N\to\infty}\frac{d_n}{N-1}=\frac1n.
```

This is also the limiting mean number of visits to $n$ in a trip from 1
back to 1. Its square root is $n^{-1/2}$. Applying the signed parity
filter $I-2P_2$ to the powers $r_n^s$, with $P_2$ retaining the even
coordinates, gives for $\Re s\gt0$ the paired series

```math
\sum_{j\ge1}\left(r_{2j-1}^s-r_{2j}^s\right)
=(1-2^{1-s})\zeta(s).
```

At $s=1$ the right side is interpreted by continuity. The identity
follows by collecting even terms for $\Re s\gt1$ and continuing the
paired series, whose terms are $O_s(j^{-\Re s-1})$. At $s=1/2+it$
the terms before pairing have magnitudes $\sqrt{r_n}$. Their squared
magnitudes sum to infinity. A zero is cancellation in this **signed**
measurement. The original meeting probabilities are positive.

## 1. The zero-free line from one Gram test

Index coordinates by prime powers $p^k$ with $k\ge1$. For real
$\sigma\gt1$ take a positive vector $v$ and a diagonal unitary $U$,

```math
v_{p,k}=r_{p^k}^{\sigma/2}/\sqrt{k},\qquad
(Uv)_{p,k}=p^{-ikt}v_{p,k}.
```

The factor $1/k$ in the squared lengths comes from the geometric
factor of the sieve. Expand $-\log(1-z)=\sum_{k\ge1}z^k/k$ in each
[Euler factor](https://dlmf.nist.gov/25.2#E11). Absolute convergence
gives, for $j=0,1,2$,

```math
\Re\langle v,U^jv\rangle
=\sum_p\sum_{k\ge1}\frac{\cos(jkt\log p)}{k p^{k\sigma}}
=\log\lvert\zeta(\sigma+ijt)\rvert.
```

The real Gram of $v,Uv,U^2v$ has constant diagonal $a$, first
off-diagonal $b$ and second off-diagonal $c$, in the order above. Test
the integer vector $(1,2,1)$. Its squared length gives the entire argument,

```math
0\le\tfrac12\lVert v+2Uv+U^2v\rVert^2
=3a+4b+c
=\log\left(\zeta(\sigma)^3
 \lvert\zeta(\sigma+it)\rvert^4
 \lvert\zeta(\sigma+2it)\rvert\right).
```

If $t\ne0$ and $\zeta(1+it)=0$, put $\sigma=1+\epsilon$. The three
factors in the logarithm are respectively $O(\epsilon^{-3})$,
$O(\epsilon^4)$ and $O(1)$. Their product tends to zero, but the
squared length makes it at least one. At $t=0$ there is a pole.
This proves nonvanishing on the whole line away from that pole.

Only a simple pole at 1 and holomorphy elsewhere near this line are
needed. For completeness, integrating the counting function $\lfloor x\rfloor$
for $\Re s\gt1$ and separating its fractional part gives

```math
\zeta(s)=\frac{s}{s-1}-
s\int_1^\infty (x-\lfloor x\rfloor)x^{-s-1}\;dx.
```

The integral converges locally uniformly for $\Re s\gt0$. This proof
uses neither the prime number theorem nor the functional equation.

**Why these three coordinates?** A primitive integer row on three
consecutive sites killing both constants and linear functions must,
up to sign, be $(1,-2,1)$. Alternating its signs gives $(1,2,1)$.
Equivalently, the polynomial $(1-z)^2$ has a double zero at 1 and
$(1+z)^2$ has a double zero at $-1$. The Gram calculation is the
classical $3,4,1$ argument in these coordinates.

### A consequence for remaining primes

Fix any finite set of processed primes and remove their coordinates.
The remaining Euler product $Z(s)$ differs from zeta by finitely many
factors $1-p^{-s}$, nonzero on this line. For fixed real $t\ne0$ its
Euler logarithm at $\sigma+it$ stays bounded as $\sigma\downarrow1$.
Indeed a local analytic logarithm exists at $1+it$ and differs on the
connected overlap with $\Re s\gt1$ by a constant multiple of $2\pi i$.
Meanwhile $\log Z(\sigma)$ diverges. All higher powers together have
absolute contribution at most
$\sum_{n\ge2}\sum_{k\ge2}n^{-k}=\sum_{n\ge2}1/(n(n-1))=1$.

It follows that, summing over unprocessed primes only,

```math
\lim_{\sigma\downarrow1}
\frac{\sum_p p^{-\sigma}e^{-it\log p}}{\sum_p p^{-\sigma}}=0.
```

The same holds at every nonzero integer multiple of $t$. By approximation
of continuous periodic functions by trigonometric polynomials, these
weighted prime phases tend to the uniform law on the circle. This concerns
the explicit weights $p^{-\sigma}$ as $\sigma$ decreases to one. It
asserts no uniformity for a fixed finite prime sample.

## 2. A single simple zero by contraction

Switch back to $(1,-2,1)$. The diagonal of $I-3P_2+2P_4$ repeats
$1,-2,1,0$. For $m=4j+2$ and $f(x)=x^{-s}$,

```math
f(m-1)-2f(m)+f(m+1)
=\int_{-1}^{1}(1-\lvert y\rvert)f''(m+y)\;dy.
```

Let $T$ be the sum of those unit-height triangles centered at $4j+2$,
$j\ge0$. They have disjoint interiors. Summing and collecting multiples
of 2 and 4 first for $\Re s\gt1$ gives

```math
M(s)=\int_1^\infty T(x)x^{-s-2}\;dx,\qquad
s(s+1)M(s)=(1-2^{1-s})(1-2^{-s})\zeta(s).
```

The integral is holomorphic for $\Re s\gt-1$ by local domination.
Thus in the open critical strip $M$ and zeta have the same zeros with
the same multiplicities. At fixed $\sigma$ in that strip, the positive
density $T(x)x^{-\sigma-2}/M(\sigma)$ has unit integral. Multiplying
its square root by $x^{-it}$ leaves that density unchanged. Its overlap
with the original root is $M(\sigma+it)/M(\sigma)$. A zero makes these
two unit vectors orthogonal. The phase and the filter are additional
choices in the model.

### Sampling this density from a meeting

The construction has a direct experiment starting from the limiting
meeting law $q_n=1/(\zeta(2)n^2)$. Draw a meeting label $n$ and two
independent uniform numbers $U,V$ on $[0,1]$, independent of $n$.
Set $X=4n-2+U-V$. Accept it with probability $n^2 X^{-\sigma-2}$,
which is at most one since $X\ge4n-3\ge n$ and $\sigma\gt0$.

The difference $U-V$ has the triangular density $1-\lvert y\rvert$
on $[-1,1]$. At a point $x$ under tent $n$, multiplying the proposal
density by the acceptance probability cancels the factor $n^{-2}$.
The acceptance rate is $M(\sigma)/\zeta(2)$ and the accepted density
is exactly the one above. Thus the question for a zero is precise.
**At which frequencies do the phases of accepted meetings average to
zero?** For independent accepted samples $X,Y$, the probability of
projecting the shifted unit vector back onto the original one is

```math
\left\lvert\mathbb E[X^{-it}]\right\rvert^2
=\mathbb E[\cos(t(\log X-\log Y))]
=\frac{\lvert M(\sigma+it)\rvert^2}{M(\sigma)^2}.
```

The cosine can have either sign. This is how the projection probability
can vanish even though every label still has a positive meeting weight.

### The short proof

Use the closed disk $D$ with center $c=1/2+14.135i$ and radius
$r=1/100$. The [finite check below](#checking-the-two-input-bounds)
gives

```math
\lvert M(c)\rvert\lt0.000030,\qquad
\lvert M'(c)\rvert\gt0.015.
```

The triangles do the rest. Since $0\le T\le1$ and $\Re s\ge0.49$
on $D$, differentiating twice gives

```math
\lvert M''(s)\rvert\le
\int_1^\infty(\log x)^2 x^{-2.49}\;dx
=\frac{2}{1.49^3}\lt0.61.
```

Set $F(s)=s-M(s)/M'(c)$. The derivative in the denominator is fixed.
Integrating on straight segments in the disk gives

```math
\lvert F(c)-c\rvert\lt0.002,\qquad
\sup_D\lvert F'\rvert\le
\frac{r\sup_D\lvert M''\rvert}{\lvert M'(c)\rvert}\lt0.41.
```

Thus $F$ maps $D$ into itself because $0.002+0.41r\lt r$. Starting
at $c$, successive increments shrink by a factor at most $0.41$.
Their sum converges in the disk to a fixed point. Two distinct fixed
points would contradict the same distance contraction. At the fixed
point $M$ vanishes and $M'$ cannot vanish, since then $F'=1$.

The [functional equation](https://dlmf.nist.gov/25.4#E1) and complex
conjugation preserve the **zero set** under $s\mapsto1-\overline{s}$
in the strip. This reflection preserves $D$. Its unique zero must be
fixed. Hence its real part is exactly $1/2$ and
$14.125\lt\Im s\lt14.145$.

One can also use Rouché’s theorem. On the boundary, the error from
replacing $M(s)$ by $M'(c)(s-c)$ is at most
$\lvert M(c)\rvert+0.61r^2/2\lt61\cdot10^{-6}$, while the
linear term has magnitude greater than $150\cdot10^{-6}$.

### Reading multiplicity from a probability

Fix $0\lt\sigma\lt1$ and denote the projection probability above by
$P_\sigma(t)$. Suppose $\rho=\sigma+i\gamma$ is a zero of order $m$.
Write $M(s)=(s-\rho)^m G(s)$ locally, with $G(\rho)\ne0$. Then

```math
P_\sigma(\gamma+h)
=h^{2m}\frac{\lvert G(\rho+ih)\rvert^2}{M(\sigma)^2}.
```

In particular a zero of the probability comes from a simple zeta zero
exactly when the second derivative of the probability is positive there.
The order doubles because the detector squares the modulus. Equivalently,
with $X,Y$ independent accepted meetings and $D_X=\log X-\log Y$,

```math
P_\sigma''(\gamma)
=-\mathbb E[D_X^2\cos(\gamma D_X)]
=\frac{2\lvert M'(\rho)\rvert^2}{M(\sigma)^2}.
```

The log moments are finite by the same integral comparison used for
the curvature. The last equality uses $M(\rho)=0$.

For the certified zero, the constants even give a bound throughout
the vertical diameter. Along a segment from $\rho$ to $s$ in the disk,
$\lvert M'(z)-M'(c)\rvert\le0.61r$. Subtract the linear term
$M'(c)(s-\rho)$ before taking absolute values. This gives
$\lvert M(s)\rvert\ge(0.015-0.0061)\lvert s-\rho\rvert$.
Since $M(1/2)\le\int_1^\infty x^{-5/2}\;dx=2/3$, we get

```math
P_{1/2}(t)\ge\frac{(t-\gamma)^2}{6000}
\quad\text{for }\lvert t-14.135\rvert\le0.01,
\qquad P_{1/2}''(\gamma)\gt1/3000.
```

The strict curvature bound follows from $(0.0089\cdot3/2)^2\gt1/6000$.
This inference uses the exact amplitude law. Finite samples can only
estimate the expectation.

### Checking the two input bounds

Run the [certificate](../src/lattice_filtration_equations/sieve_zero_certificate.py)
from the repository root. It uses only Python integers and fractions.
No table of zeros, floating-point logarithm or zeta evaluation is used.

```bash
python -I -S -B src/lattice_filtration_equations/sieve_zero_certificate.py
```

```pycon
>>> from runpy import run_path
>>> proof = run_path("src/lattice_filtration_equations/sieve_zero_certificate.py")["certify"]()
>>> proof["value_upper"], proof["slope_lower"], proof["contraction_upper"]
(Fraction(3, 100000), Fraction(3, 200), Fraction(41, 100))

```

Here is how to audit the arithmetic. Let $M_J$ integrate just the first
$J=100$ triangles. Write $H_J(s)=s(s+1)M_J(s)$, a sum of the 100 second
differences above. Its derivative uses $-(\log n)n^{-s}$ in place of
$n^{-s}$. The sum of the absolute integer weights is $4J=400$.

1. **Logarithms.** Set $S=10^{14}$. Write $n=2^e u$, $1\le u\lt2$,
   $e\le8$. Use the first 16 terms of
   $\log u=2\sum_{j\ge0}y^{2j+1}/(2j+1)$ with $y=(u-1)/(u+1)$.
   For $\log2$ take $y=1/3$. Each omitted tail is at most
   $2(1/3)^{33}/(33(1-1/9))$. Nine such tails cost less than $1/S$.
   Rounding down once gives $0\le\log n-\ell_n\lt2/S$.
2. **Powers.** Check $\ell_n+2/S\lt6$ and $\lvert c\rvert\lt15$.
   Evaluate the degree-280 exponential polynomial at $z=-c\ell_n$
   by exact complex Horner arithmetic. Along the segment from 0 to $z$
   the exponential has modulus at most one. Taylor’s integral remainder
   is at most $90^{281}/281!\lt1/S$. Moving the log argument costs at
   most $30/S$ by the same derivative bound. Rounding both coordinates
   down costs less than $2/S$. The total error is below $33/S$ per
   power and below $(6\cdot33+2)/S$ per derivative.
3. **Finite sum.** Both errors after summing are below $10^{-9}$.
   Comparing squared moduli with this margin gives
   $\lvert H_J(c)\rvert\lt0.0014$ and $\lvert H'_J(c)\rvert\gt3.15$.
   Since $200\lt\lvert c(c+1)\rvert\lt202$ and $\lvert2c+1\rvert\lt29$,
   division and the product rule give $\lvert M_J(c)\rvert\lt7\cdot10^{-6}$
   and $\lvert M'_J(c)\rvert\gt(3.15-29\cdot7\cdot10^{-6})/202\gt0.0155$.
4. **Infinite tail.** A triangle has area one. Bound each omitted
   integral by the maximum of $x^{-5/2}$ or $(\log x)x^{-5/2}$ at its
   left endpoint. Both decrease here. The left endpoints start at 401
   and are spaced by 4, so their sums are at most one quarter of the
   corresponding integrals from $X=397$. The first bound is
   $X^{-3/2}/6\lt22\cdot10^{-6}$. The second is this bound times
   $\log X+2/3\lt6+2/3$. Adding these errors to the value estimate and
   subtracting them from the derivative estimate gives the two inputs.

### What the symmetry alone cannot prove

Even a positive probability law with reflection symmetry can have
off-line transform zeros. On labels $1,16,256$ take masses $(2,5,2)/9$
and use log phases centered at 16. The overlap on the line extends to

```math
B(s)=\frac{5+2\cdot16^{s-1/2}+2\cdot16^{1/2-s}}{9}=B(1-s).
```

Yet $18\cdot16^{-s}B(s)=(1+2\cdot16^{-s})(1+8\cdot16^{-s})$.
At height $\pi/\log16$ this vanishes at real parts $1/4$ and $3/4$.
This finite example shows why the uniqueness step matters. Extending
the disk proof to **all** nontrivial zeros would require additional
estimates and a global counting argument.

### Sources and scope

- [NIST DLMF §25.2](https://dlmf.nist.gov/25.2) supplies the Euler
  product and alternating identity. [§25.10](https://dlmf.nist.gov/25.10)
  records the zero-free line, its history and the critical strip.
- [Granville, *Pretentiousness in analytic number theory*, pp. 6–7](https://dms.umontreal.ca/~andrew/PDF/EdinLecture.pdf#page=6)
  discusses the classical phase-doubling argument.
- [Platt and Trudgian](https://doi.org/10.1112/blms.12460) rigorously
  verified simplicity and critical-line location much farther up the
  strip. The small disk here is an independent teaching example.
- [The Lean file](../lean/LatticeFiltration/Sieve/Amplitude.lean)
  checks the integer filter, Gram and margin implications. The rational
  program checks finite inequalities. The calculus, convergence and
  reflection arguments are written proofs. No novelty or full formal
  verification is claimed.
