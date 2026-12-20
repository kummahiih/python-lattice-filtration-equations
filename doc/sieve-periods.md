# CLXXXIX — How many sieve periods protect a qubit?

The six alternating signs in the [previous chapter](quantum-sieve.md)
are already in the literature. Pirandola and coauthors wrote down
the same two six-component vectors in 2008. The question that remains
is what the **sieve** forces us to do.

Keep the multiples marked first by 3. Replace the other class, marked
first by 5, with the class marked first by 7. Now four pairs of sites
can meet where only one pair could meet before. Their contributions
can cancel each other. We need **two periods** if we can change the
magnitudes, or **three periods** if we change only the phases.

A period is one complete repeat of the divisibility tests through
prime $q$. A codeword must use every site in its class and no others.
The nine errors combine a position shift of $-1,0,1$ with a phase step
of $-1,0,1$. Here is the minimum number of periods for each model.

| Second prime $q$ | Sites per period | Free amplitudes | Equal magnitudes | Rational ratios |
| --- | ---: | ---: | ---: | ---: |
| 5 | 30 | 6 | 6 | 6 |
| 7 | 210 | 2 | 3 | 3 |
| 11 or larger | Product of primes through $q$ | 1 | 3 | 3 |

The last two columns impose separate restrictions. The equal-magnitude
column allows arbitrary phases. The rational column allows different
magnitudes, provided that dividing each word by one of its nonzero
entries gives rational numbers.

Fewer periods can cost **more levels**. The first three unrestricted
examples use 180, 420 and 2,310 levels. Without these support constraints
the standard finite GKP example uses 18. The question here is the cost
of keeping a specified set of sites.

[Published paper v3, Sections 6–8](https://certxiv.org/abs/certxiv:2612.00131v3) ·
[Literature survey](../neighbors.md#quantum-error-correction-on-sieve-supports) ·
[Python](../src/lattice_filtration_equations/sieve_periods.py) ·
[Tests](../tests/test_sieve_periods.py) ·
[Lean](../lean/LatticeFiltration/SievePeriods.lean)

## 1. Which part was already known?

Write $|30t+r\rangle=|t\rangle\otimes|r\rangle$. In the explicit
six-period construction of CLXXXVIII the two states factor as

```math
|0_L\rangle=f_0\otimes u_3,\qquad
|1_L\rangle=f_3\otimes u_5,
```

where $u_3,u_5$ are normalized uniform states on the respective residue
sets and the two block vectors are

```math
f_0=(1,1,1,1,1,1)/\sqrt6,\qquad
f_3=(1,-1,1,-1,1,-1)/\sqrt6.
```

[Gottesman, Kitaev and Preskill, equation (17)](https://arxiv.org/pdf/quant-ph/0008040#page=3)
give the same two-dimensional block subspace by taking $n=2,r_1=1,r_2=3$.
Their basis consists of uniform states on the even and odd sites.
Taking the normalized sum and difference gives the displayed vectors.
[Pirandola et al., equations (13)–(15)](https://arxiv.org/pdf/0705.1099#page=2)
give these vectors explicitly for phase shifts.

For the full 180-level code a phase step multiplies a term by
$e^{2\pi it/6}e^{2\pi ir/180}$. A position step changes the residue
without a carry on the occupied sites. This explains why the known
phase code appears on one register and why the residue sets still
matter. The lower bound of CLXXXVIII even allows amplitudes that
do not split into block and residue factors.

## 2. Turning recovery into five Fourier tests

Let $S$ be the product of the primes strictly below $q$, let $M=qS$
and take $L$ copies of this period on a ring of $N=ML$ sites. The
ordered sieve assigns a site to the first prime that divides it.
The two supports are

```math
A_3=\lbrace x:x\equiv3\pmod6\rbrace,\qquad
A_q=\lbrace qu:0\le u\lt LS,\ \gcd(u,S)=1\rbrace
```

with $0\le x\lt N$. Write $U,V$ for the two amplitude vectors on
these supports. Normalize each separately after choosing its weights.

A shift $X$ sends $|x\rangle$ to $|x+1\bmod N\rangle$ and a phase
step $Z$ multiplies it by $\omega^x$ for $\omega=e^{2\pi i/N}$.
We correct $X^aZ^b$ for $a,b\in\lbrace-1,0,1\rbrace$. Comparing two
errors gives, up to a common phase, $X^hZ^d$ with $-2\le h,d\le2$.
All 25 differences occur. Define

```math
B_{U,V}(h,d)=\langle V|X^hZ^d|U\rangle
 =\sum_{x=0}^{N-1}U_x\overline{V_{x+h}}\omega^{dx}.
```

Indices wrap around the ring. In signal processing this is the
[periodic cross-ambiguity function](https://arxiv.org/pdf/2202.04793#page=3).
The [Knill–Laflamme conditions](https://arxiv.org/pdf/quant-ph/9604034#page=13)
require zero cross overlaps and equal normalized self overlaps.
Our constructions make both self overlaps zero away from $(0,0)$.
Consequently the 18 error images are orthonormal. One can identify
the two-dimensional error space and undo its error without learning
the logical state.

Both supports consist of odd numbers. Within one support no distinct
sites differ by one or two. Between the two supports the only
possibilities are $h=2$ and $h=-2$. Call a pair $x,x+h$ with
$x\in A_3$ and $x+h\in A_q$ a **crossing**. For either direction
the products $U_x\overline{V_{x+h}}$ must sum to zero after each of
the five phase modulations $d=-2,-1,0,1,2$. Reverse comparisons follow
by conjugation and a phase.

For a fixed direction, at most five nonzero products cannot pass
these tests. With $k\le5$ products, take $k$ consecutive frequencies.
The coefficient matrix is Vandermonde on distinct nodes $\omega^x$
after rescaling each column, so its determinant is nonzero. This is
the [consecutive-zero bound](../neighbors.md#the-same-calculations-in-fourier-analysis).
For $q=5$ there is one crossing per direction per period. The bound
forces six periods, and Section 1 gives the construction.

## 3. Four crossings and a golden-ratio weight

For $q=7$ one period contains 210 sites. The eight residues in $A_7$
split into two rows. Each row has step 42.

| Shift from $A_3$ | Sources in $A_3$ | Destinations in $A_7$ |
| --- | --- | --- |
| $+2$ | 75, 117, 159, 201 | 77, 119, 161, 203 |
| $-2$ | 9, 51, 93, 135 | 7, 49, 91, 133 |

One period fails by the four-column Vandermonde test. For two periods
take $U$ constant on $A_3$. In the first period give each row of
$A_7$ the weights

```math
w=(1,-\tau,-\tau,1),\qquad \tau=(\sqrt5-1)/2.
```

Negate them in the second period. The verification uses two different
polynomials, one for the amplitudes and one for their squares.

**Cross overlaps.** The second period multiplies each contribution
by $-(-1)^d$, so all even $d$ cancel. For $d=\pm1$ the step of 42
in 420 sites gives $z=e^{\pm 2\pi i/10}$. After removing a common
factor the remaining sum is

```math
P(z)=1-\tau z-\tau z^2+z^3
    =(1+z)(1-(1+\tau)z+z^2)=0
```

because $z+z^{-1}=1+\tau$.

**Self overlaps.** For $V$ the squared weights repeat unchanged,
so odd $d$ cancel. For $d=\pm2$ we have $z=e^{\pm2\pi i/5}$ and
$z+z^{-1}=\tau$. Using $\tau^2=1-\tau$ gives

```math
Q(z)=1+\tau^2z+\tau^2z^2+z^3
    =(1+z)(1-\tau z+z^2)=0.
```

For $U$ the support is an equally spaced progression of $N/6$ sites,
so its four nonconstant phase sums vanish by a geometric series.
Thus two periods suffice.

### Why the square root is forced

Even with arbitrary complex amplitudes the crossing products at the
minimum carry arithmetic information. Write $c_{tj}$ for the four
products in the $+2$ row in period $t$, ordered by $j=0,1,2,3$.
Form the polynomials with coefficients $c_{0j}-c_{1j}$ and
$c_{0j}+c_{1j}$. At least one polynomial is nonzero.

The difference polynomial vanishes at the two tenth roots just
used, and the sum polynomial at the two fifth roots. These are two
separate equations for each polynomial, even for complex coefficients.
A nonzero one therefore has the form

```math
p_0+p_1z+p_2z^2+p_3z^3=(a+bz)(1-\lambda z+z^2),
\qquad \lambda\in\lbrace1+\tau,\tau\rbrace.
```

Comparing coefficients yields

```math
p_3-p_1=\lambda p_0,\qquad p_0-p_2=\lambda p_3.
```

At least one endpoint is nonzero. Division recovers $\lambda$, hence
$\sqrt5$, from the ratios of the eight crossing products. In particular
two periods cannot work if both words have rational ratios. This
conclusion concerns the field generated by the ratios. It does not
force the individual amplitudes to equal the displayed weights.

```pycon
>>> from lattice_filtration_equations.sieve_periods import (
...     example, failed_moments, crossing_matrix)
>>> n, u, v = example(7)
>>> n, len(u), len(v)
(420, 70, 16)
>>> [x for x in v if x < 210 and x-2 in u]
[77, 119, 161, 203]
>>> failed_moments(n, u, v)
()

```

## 4. One period for every prime from 11 onward

For $q\ge11$, both 5 and 7 divide $S$. We can use the factor at 7
to cancel the crossings, and the two factors together to cancel
the self overlaps. Set $L=1$ and keep $U$ constant on $A_3$.

Use Chinese remainder coordinates

```math
u_p=u(S/p)^{-1}\pmod p,\qquad
\frac uS\equiv\sum_{p\mid S}\frac{u_p}{p}\pmod1,
```

where the sum is over primes and the inverse is modulo $p$.
Indeed $\sum_p u_p(S/p)$ agrees with $u$ modulo every prime divisor
of $S$. The coordinates of a unit vary independently over the
nonzero residues. Choose

```math
V_{qu}=\sin(2\pi u_5/5)\sin(2\pi\cdot3u_7/7).
```

Neither sine vanishes on a nonzero residue of its respective prime.
The following cancellations use the identity that the sum of an
additive character over all residues modulo $p$ is zero unless its
frequency is divisible by $p$. Each sine vanishes at zero, so we
can include that missing term in the local sums.

- For a crossing with endpoint $qu$, the condition
  $qu-h\equiv3\pmod6$ restricts only the coordinates at 2 and 3.
  The phase at the source differs from $e^{2\pi idu/S}$ by the
  fixed factor $\omega^{-dh}$. At 7, expansion of the sine leaves
  frequencies $d\pm3$. Neither is zero modulo 7 for $|d|\le2$.
- For a self overlap at $d=\pm1$, squaring the sine at 5 gives
  frequencies $0,\pm2$. Adding $d$ leaves no zero modulo 5.
- For a self overlap at $d=\pm2$, squaring the sine at 7 gives
  frequencies $0,\pm6$. Adding $d$ leaves no zero modulo 7.

Each required sum has a zero factor. The other primes can enlarge
the period without changing the argument.

```pycon
>>> n, u, v = example(11)
>>> n, len(u), len(v), failed_moments(n, u, v)
(2310, 385, 48, ())

```

## 5. Why constant magnitudes need three periods

For every $q\ge7$, suppose each word has constant magnitude on its
own support. If $L=1$ or $L=2$, choose the allowed phase difference
$d=L$. The self overlap of the class of 3 vanishes. For the class
of $q$ the $L$ periods reinforce each other. After normalization
the overlap is

```math
\frac{1}{\varphi(S)}
\sum_{u\in(\mathbb Z/S\mathbb Z)^\times} e^{2\pi iu/S}
=\frac{\mu(S)}{\varphi(S)}\ne0.
```

Here $\varphi$ counts units and $\mu$ is the Möbius function.
This [Ramanujan sum](https://arxiv.org/pdf/1104.1906#page=1)
factors into one sum of $-1$ for each prime dividing the squarefree
integer $S$. Phases inside the words disappear from this test.
For $q=7,L=2$ the two values are $0$ and $-1/8$.

For **three periods**, use a constant first word and repeat the same
signs in the second word. At $qu$ take $+1$ for $u\bmod5$ equal to
1 or 2 and $-1$ for 3 or 4. Every nonzero tested $d$ cancels across
the three copies. At $d=0$ the condition modulo 6 for either crossing
leaves all four nonzero residues at 5 equally frequent. The signs
sum to zero. This also supplies a code with rational amplitude ratios.

```pycon
>>> [(q, example(q, flat=True)[0]) for q in (5, 7, 11)]
[(5, 180), (7, 630), (11, 6930)]
>>> failed_moments(*example(7, flat=True))
()

```

## 6. The integer lattice behind the three-period answer

Fix $q\ge7$ and the shift $+2$. Write $T=S/6$ and $m=\varphi(T)$.
Choose $a\in\lbrace1,5\rbrace$ with $qa\equiv5\pmod6$.
In one period, the endpoints of the crossings are exactly
$q(a+6j)$ for

```math
J=\lbrace j:0\le j\lt T,\ \gcd(a+6j,T)=1\rbrace.
```

The set $J$ is a translate of the units modulo $T$ because 6 is
invertible there. Thus it has $m$ elements. Remove the common phase
from the offset $qa-2$. With $\zeta_n=e^{2\pi i/n}$, the integer
kernel $K_L$ consists of arrays $c_{tj}$ satisfying

```math
\sum_{j\in J}\sum_{t=0}^{L-1} c_{tj}
     \zeta_{LT}^{d(j+Tt)}=0,\qquad -2\le d\le2.
```

This lattice records one direction of crossing products. Membership
alone does not check the self overlaps or construct the two words.

### A squarefree basis

For squarefree $n$ the primitive $n$-th roots form a rational
basis of $\mathbb Q(\zeta_n)$, as noted in
[Conrad, Section 3](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf#page=2).
A short proof uses the same Chinese remainder coordinates.
Every power of $\zeta_n$ is a product of local prime-order roots.
A local factor 1 can be replaced by minus the sum of the nontrivial
local roots. The products with no trivial factor therefore span.
They are exactly the $\varphi(n)$ primitive roots, matching the
degree of the cyclotomic field. A common rotation of the basis or
a permutation by a unit preserves independence.

### The first three kernels

- **One period.** The equation at $d=1$ uses a translate of the
  primitive $T$-th roots. Independence forces every coefficient
  to vanish.
- **Two periods.** The equation at $d=2$ forces
  $c_{0j}+c_{1j}=0$ for every $j$. For $d=1$ use
  $\zeta_{2T}=-\zeta_T^{(T+1)/2}$ since $T$ is odd. After absorbing
  the signs $(-1)^j$, the basis forces $c_{0j}-c_{1j}=0$.
- **Three periods.** Factor $\zeta_{3T}^{j+Tt}$ as
  $\zeta_T^{bj}\zeta_3^{ej+t}$ where $3b\equiv1\pmod T$ and
  $Te\equiv1\pmod3$. The rotated $T$-basis multiplied by the
  two factors $\zeta_3,\zeta_3^2$ gives a rational basis for order
  $3T$, by the same squarefree argument. Therefore the $d=1$
  equation forces each three-term sum over $t$ to vanish
  separately. Rational coefficients of $1,\zeta_3,\zeta_3^2$
  must then be equal within each column. The remaining nonzero
  frequencies automatically cancel. Frequency zero forces the
  repeated row to have sum zero.

We have proved

```math
K_1=K_2=0,\qquad
K_3=\lbrace(w,w,w):w\in\mathbb Z^m,\ \sum_j w_j=0\rbrace.
```

When the words have rational ratios, all the crossing products can
be rescaled by a common nonzero factor to integers. Their entries
are nonzero by full support. This rules out one and two periods
and completes the table.

The zero-sum row is the root lattice of type $A_{m-1}$. Repeating
it three times multiplies the Gram matrix by three. In the basis
of successive coordinate differences the diagonal is 6, the two
neighboring diagonals are $-3$ and all other entries vanish. Its
determinant is $3^{m-1}m$, by the tridiagonal determinant recurrence.
The shortest squared length is 6 because a nonzero integer row
of sum zero needs at least two nonzero entries. Such a shortest
vector leaves zeros for $m\ge4$, which explains why a short vector
alone does not supply a full-support code.

With **every product nonzero**, the shortest squared length rises
to $3m$. Each entry now contributes at least one per copy. Equality
requires a row of signs with as many pluses as minuses. The signs in
Section 5 attain this bound. For $q=7$ the unconstrained minimum is
6 and the full-support minimum is 12.

```pycon
>>> def nullity(q, periods):
...     matrix = crossing_matrix(q, periods)
...     return matrix.cols - matrix.rank()
>>> [[nullity(q, n) for n in (1, 2, 3)] for q in (7, 11)]
[[0, 0, 3], [0, 0, 23]]
>>> from sympy import Matrix
>>> D = Matrix([[1, 0, 0], [-1, 1, 0], [0, -1, 1], [0, 0, -1]])
>>> basis = Matrix.vstack(D, D, D)
>>> (crossing_matrix(7, 3)*basis).is_zero_matrix, (basis.T*basis).det()
(True, 108)

```

## 7. Exact checks and their limits

The [replay](../src/lattice_filtration_equations/sieve_periods.py)
stores each amplitude as a sum of powers of $\omega$. At 7 it uses
$\tau=\zeta_5+\zeta_5^{-1}$. At 11 it replaces each sine by the
difference of two roots, multiplying the whole word by a harmless
common scalar. For a sum $A=\sum_i a_i\omega^i$ with integer
coefficients it tests

```math
\sum_{\gcd(k,N)=1}\left|\sum_i a_i\omega^{ik}\right|^2
  = \sum_{i,j}a_i a_j c_N(i-j),
```

where $k$ runs over residues modulo $N$ and $c_N$ is the Ramanujan
sum. The left side is zero exactly when $A=0$, since it includes
$k=1$ and all the terms are its squared conjugate magnitudes.
The divisor formula on the right uses only integers.

The four ordered pairs of words and 25 differences yield 100
comparisons. The two self comparisons at the origin are norms.
The verifier checks every occupied amplitude and the other 98 zeros
for each example. The [tests](../tests/test_sieve_periods.py)
independently reduce the 420-level overlaps modulo $\Phi_{420}$,
check the integer basis at 7 and deliberately alter successful words.

[Lean](../lean/LatticeFiltration/SievePeriods.lean) checks the finite
crossings at 7, the two cubic coefficient lists, the integer equations
for the repeated row and its Gram form at 7, the full-support length
bound for arbitrary row lengths, and the local frequency exclusions
for 5 and 7. For $q=7,L=3$ we have $J=\lbrace1,2,3,4\rbrace$.
Lean's coefficient list divides the $d=1$ equation by $\zeta_{15}$
before reducing modulo $\Phi_{15}$, so its exponents start at zero.
The general Fourier and cyclotomic arguments,
the quantum correction criterion and the derivation of the coefficient
equations are in the text. [Proof scope](../lean/README.md#clxxxix--sieve-periods)

```bash
python -m lattice_filtration_equations.sieve_periods
python -m doctest -v doc/sieve-periods.md
python -m unittest discover -s tests -p test_sieve_periods.py -v
lake build LatticeFiltration.SievePeriods
lake env leanchecker -v LatticeFiltration.SievePeriods
```

The [survey](../neighbors.md#quantum-error-correction-on-sieve-supports)
distinguishes known methods from the calculations for these supports.
The table concerns the pair with first class 3. Other pairs can
restrict different Chinese remainder coordinates, so the one-period
argument requires a fresh check for them.
