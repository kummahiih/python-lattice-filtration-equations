# DSP V — Which multiple-input category equations realize prescribed arithmetic behavior?

[Sampled systems](examples/sampled-systems.md) · [DSP III](stream-equations.md) · [DSP IV](arithmetic-rewrites.md) · [Implementation](../src/lattice_filtration_equations/block_inverse.py) · [Tests](../tests/test_block_inverse.py) · [Lean scope](../lean/README.md#dsp-v--multiple-inputs)

An instrument receives two integer signals. It accepts a record when
the two samples at the last tick have the same parity, and at every
earlier tick their difference is a multiple of four. **Which equation
could the instrument be running?** Here is one answer, with $t$ a
unit delay and zero prehistory.

```math
y_1=(x_1+x_2)/2,\qquad y_2=t(x_1-x_2)/4 .
```

A half-sum and a delayed quarter-difference work. Does one output
suffice? Can one recover an equation without being given either
formula? And does reconstructing the tests give a way to migrate
a running implementation to the reconstructed one?

```pycon
>>> from sympy import Matrix, diag, eye, zeros
>>> from lattice_filtration_equations.block_inverse import (
...     BlockBehavior, residual_chain, terminal_reach)
>>> L = Matrix([[4, 1], [0, 1]])   # basis columns for the continuing rule
>>> K = Matrix([[2, 1], [0, 1]])   # one tick at the boundary
>>> task = BlockBehavior((L,), K)
>>> task.channels, [task.index(n) for n in range(5)]
(2, [1, 2, 8, 32, 128])
>>> task.accepts([(1, 1), (2, 0)]), task.accepts([(2, 0), (1, 1)])
(True, False)
>>> answer = task.synthesize()
>>> trace = answer.run([(1, 1), (2, 0)])
>>> all(v.is_Integer for y in trace.outputs for v in y)
True
>>> any(not v.is_Integer for v in trace.states[-1])
True
>>> task.equivalent(BlockBehavior.from_equation(answer))
True

```

The terminal state would fail a hidden integrality test. Adding that
test would change the problem. The two-output lower bound is exact.
The synthesis below recovers **one** solution, and a separate theorem
decides whether two solutions give exactly the same accepted words.

This chapter has three accompanying investigations.

- [Ordered equations and initialized behavior](block-equations.md)
  exhibits the actual upstream terms and their evaluated edges, derives
  the matrix semantics, minimizes numerical state and studies contexts.
- [Block characters and indices](block-characters.md) proves the width,
  determinantal growth and simultaneous attainment theorems. Two ticks
  already give a canonical plane mixing times.
- [Additive rewrites](additive-rewrites.md) separates three route
  criteria and runs a parallel migration. Recombining midway can even
  beat the sum of all complete route domains.

## 1. Specify the observation before solving

Fix $m\ge1$ ordered inputs, rational signals, one clock, linear
time-invariant gates and simultaneous delay updates. A finite guarded
equation has finitely many scalar gates and registers. Cutting incoming
delay edges must break every cycle. At zero start its transfer is
$H=D+tC(I-tA)^{-1}B$, regular at zero. Conversely every rational
matrix regular at zero is realizable by such a finite equation.
The [compiler proof](block-equations.md) also handles nonzero starts
and restarts. Here $A,B,C,D$ denote **state-space** matrices.
Use $H=U/b$ for integer polynomial data with scalar $b(0)\ne0$.

For a formal bank allow arbitrary rational coefficients $H_i$ in
$H=\sum_{i\ge0}H_i t^i$, without assuming a rational function. At
horizon $N$ the lower block triangular convolution $T_N$ has blocks
$H_{i-j}$ for $i\ge j$. All public rows at all ticks are observed.
Word coordinates run oldest first. Define

```math
K_N=\lbrace x\in\mathbb Z^{mN}:T_N x\in\mathbb Z^{sN}\rbrace,\qquad
I_N=[\mathbb Z^{mN}:K_N].
```

An empty observation accepts everything. Finite banks give full
finite-index subgroups by clearing denominators at each horizon.
We study such subgroups throughout. Allow countably many formal
outputs only for the unbounded-width statement, with finitely many
active through each finite horizon.

**Compatibility.** Require the empty word, prefix inclusion
$\pi K_{N+1}\subseteq K_N$ and exact pullback
$(0,x)\in K_{N+1}\iff x\in K_N$. Here $\pi$ deletes the **last**
block. These imply stability under block delay, which can replace
prefix inclusion given exact pullback. Neither hypothesis can be
dropped in general. By [finite duality and lifting](block-characters.md),
compatibility is necessary and sufficient for a formal bank. A fixed
finite width is possible iff the numbers

```math
d(Q_N),\qquad Q_N=W_N/JW_N,\qquad
W_N=K_N^\ast/\mathbb Z^{mN}
```

are bounded. Here $J$ is transposed block delay and $d$ counts
generators. The supremum is attained. In fact one can keep already
chosen fitting taps, increasing width only as necessary. This
strengthens the compactness argument of DSP III.

## 2. Why a square basis exists

Write $S=\mathbb Z[[t]]$. Let $K_\infty$ consist of streams whose
every finite prefix passes. Finite sums and delay shifts suffice
to test every prefix of a product with any member of $S$. Thus
$K_\infty$ is an $S$-submodule of $S^m$. Exact pullback gives
$t x\in K_\infty\iff x\in K_\infty$. This saturation is essential.
The ideal $(2,t)$ of $S$ for instance fails it.

Let $\Lambda_N$ be the projection of $K_N$ to the first block,
$N\ge1$. These full lattices descend. Since the kernel is the
leading-zero copy of $K_{N-1}$, the exact index recurrence is

```math
I_0=1,\qquad I_N/I_{N-1}=[\mathbb Z^m:\Lambda_N].
```

Thus bounded first indices, stabilization, and a full-rank intersection
of the $\Lambda_N$ are equivalent. If $\Lambda_N=\Lambda$ for
$N\gt M$, of index $d$, then $I_N=I_M d^{N-M}$ for $N\ge M$.

**Stable images.** The image on the first $k$ blocks from length
$k+r$ has index $I_{k+r}/I_r$ by the same kernel calculation.
For $r\ge M$ this is $d^k$. These images are nested, hence equal
there. The stable images project onto each other by using a single
sufficiently long source. Choose successive lifts. Every infinite
word so obtained passes every finite test by prefix inclusion.
In particular the possible heads of infinite words are exactly
$\Lambda$. The argument uses no compactness of the infinite alphabet.
[Lean](../lean/LatticeFiltration/BlockInverse.lean) gives a second
proof by extending a prefix one tick at a time after cancelling
its first block.

**Basis theorem (H28).** More generally let $L$ be the group of
heads of actual infinite accepted words, of rank $a\le m$. Lift a
$\mathbb Z$-basis of $L$ to streams forming the columns of $F$.
Then $F:S^a\to K_\infty$ is an isomorphism. Indeed the constant
block determines uniquely the integral coefficient vector to subtract.
After subtraction divide by $t$ using saturation and repeat.
Each coefficient of $Fc$ is settled in finitely many steps.
The reverse inclusion uses the submodule property. The first
nonzero coefficient of $c$ proves injectivity. This also handles
$L=0$. Consequently the module is always free here, and **full**
rank is equivalent to stabilization. Under stabilization $F$ is
square. Any two such bases differ on the right by a unique member
of $\mathrm{GL}_m(S)$, since each factors uniquely through the other.
Invertibility here means a unimodular constant matrix. The inverse
coefficients follow recursively. Changing the ambient input basis
instead acts on the left and generally moves the embedded tower.

**Why lifts matter.** Without stabilization, intersecting finite
head images can give too much. Fix a nonrational 2-adic integer
$\alpha$, for instance one with binary ones at factorial positions
and zeros elsewhere. Its arbitrarily long gaps and infinitely many
ones preclude the eventual periodicity given by long division for
rationals with odd denominator. Require for $0\le i\lt N$

```math
v_i\equiv\alpha u_{i-1}\pmod {2^{N-i}},\qquad u_{-1}=0 .
```

These are finite-index congruences, compatible by inspection.
The head lattice is $\mathbb Z\oplus 2^N\mathbb Z$ since one may
choose the remaining $v_i$ independently. Yet any infinite lift
satisfies $v_{i+1}=\alpha u_i$ exactly, forcing both streams to
vanish. Even a head that survives every finite test need not lift.

## 3. The uniform inverse theorem

**Theorem (H25, H29, H30).** For a compatible tower the following
are equivalent.

1. One finite guarded rational category equation has exactly these
   arithmetic observations at every length.
2. One rational transfer matrix regular at zero has these observations.
3. For some $M\ge0$ there is an integer polynomial matrix $P$ with
   $m$ columns in $K_\infty$ and $P_0$ a basis of $\Lambda_{M+1}$.
4. The first images stabilize and $K_\infty$ has an $S$-basis
   consisting of $m$ integer polynomial columns.

Condition 3 already forces $\Lambda_N=P_0\mathbb Z^m$ for every
$N\gt M$, by descent and acceptance of those very columns.
Section 2 gives the equivalence with 4. Section 1 identifies 1
and 2. The remaining implications are constructive.

### 3.1. Necessity and a terminating algorithm

Start with $H=U/b$ and the polynomial relation
$R=[U\mid -bI_s]$. A word passes exactly when there exists an
integral polynomial pair $z=(x,y)$ of degree below $N$ satisfying
$Rz=0\bmod t^N$. The output is forced by $b(0)\ne0$.
Already $bI_m$ supplies accepted columns, so the first indices
are bounded by $|b(0)|^m$. Its constant columns can be too sparse.
We need the correct **embedded** lattice.

Put $h=\max(\deg U,\deg b)$. Keep the residual group

```math
E_N=\lbrace t^{-N}Rz:\deg z\lt N,\ Rz\equiv0\bmod t^N\rbrace
\subseteq\mathbb Z^{sh}.
```

Use integral coefficients here and set $E_0=0$. Residuals have
degree below $h$. Prepending zero gives $E_N\subseteq E_{N+1}$.
They obey one fixed transition, appending an arbitrary integral
block $w$ to the pair.

```math
E_{N+1}=\left\lbrace (e+Rw)/t:
 e\in E_N,\ w\in\mathbb Z^{m+s},\ e_0+R_0 w=0\right\rbrace .
```

The zero polynomial has zero constant coefficient even when $h=0$.
The ascending chain stabilizes in a finitely generated abelian group.
Stop at the **first equality** $E_M=E_{M+1}$. The transition proves
permanence, so this is a finite stopping certificate. It can be
later than stabilization of the first image.

Take any accepted pair of length $M+1$. Its residual also comes
from a pair $z'$ of length $M$. Consequently

```math
R(z-tz')=0,\qquad (z-tz')(0)=z(0).
```

This is an exact polynomial solution of degree at most $M$.
Thus **every** possible input head at $M+1$ has a polynomial
witness, even with polynomial output of degree at most $M$.
Take a basis of these heads. This proves 3. The same proof works
for a left matrix denominator with nonsingular constant block.

One could compute these witnesses after finding $M$ by forming
the integral kernel for the entire product $Rz$, including the
last $h$ coefficients, projecting to the input head and lifting a
column Hermite basis. For any integer matrix $T$, column HNF on
the stacked matrix with blocks $I,T$ gives both ingredients. Columns
with lower pivots give a basis of the image with explicit preimages.
The other columns have zero bottom part and span the full integral
kernel since the image pivots are independent. Using a rational
nullspace and clearing its columns individually could lose solutions.

The implementation instead repeats the transition while tracking
the **joint image of head and residual**. Keep one lifted word per
basis vector of that image. At each step append admissible blocks
to combinations of the lifts, project to the joint image again
and lift a new Hermite basis. This loses no solutions for any suffix.
Two words with the same pair allow precisely the same extensions
and give the same head and residual after extension. Order the
residual below the head. The first columns of the final basis, those
with zero residual, then give exactly the desired heads. The lifts
grow in length while the matrices submitted to Hermite elimination
for this step have dimensions bounded independently of the horizon.
This does not bound the bit sizes of intermediate coefficients.

```pycon
>>> U = (Matrix([[2, 2], [0, 0]]), Matrix([[0, 0], [1, -1]]))
>>> [e.tolist() for e in residual_chain(U, (4,))]
[[[], []], [[0], [2]], [[0], [2]]]
>>> recovered = BlockBehavior.from_fraction(U, (4,))
>>> recovered.polynomial[0] == L, recovered.boundary == K
(True, True)
>>> recovered.equivalent(task)
True

```

The [determinantal calculation](block-characters.md) gives another
stopping test for the first image. If $\delta$ is the gcd including
content of all maximal minors of $R$, the eventual ratio is
$|b(0)|^s/|\delta(0)|$. The first ratio attaining that value certifies
head stabilization. The residual algorithm additionally bounds the
degree needed to lift the **pair**. Neither test relies on seeing
two consecutive equal head images.

### 3.2. Sufficiency from a boundary and a polynomial

Take any accepted matrix $P$ as in 3. For $n\ge M$ put
$c=P_0^{-1}x_0$. Then

```math
x\in K_{n+1}
\iff c\in\mathbb Z^m\quad\text{and}\quad
(x-Pc)/t\bmod t^n\in K_n .
```

The forward implication uses the head test. For integral $c$ the
equivalence follows in both directions by translation by an accepted
word and exact leading-zero pullback. Shorter words are tested at
$M$ by prepending zeros. In particular for $N\ge M$ the word has a
unique decomposition

```math
x=P\sum_{j=0}^{N-M-1}c_j t^j+t^{N-M}w\bmod t^N,
\qquad c_j\in\mathbb Z^m,\quad w\in K_M .
```

An empty sum is zero. This proves uniqueness from $P,K_M$. It also
describes the API with no prior tower. Require a full block-delay
stable boundary containing the truncated columns of $P$. The first
extension has generators $P$ and $tK_M$. Their prefixes pass at
$M$ by these two requirements. The leading-zero kernel is exactly
$tK_M$ by nonsingularity of $P_0$. Repeat, using prefix inclusion
at the preceding step. Below $M$, leading-zero preimages inherit
prefix inclusion by boundary delay stability. This constructs a
compatible extension, including $M=0$.

Now solve **one finite inverse problem** at $N=M+1$. Take minimum
terminal characters in tap order and assemble the polynomial matrix
$V$ of their first $N$ coefficients. Form

```math
F=VP\bmod t^N,\qquad H=F P^{-1}.
```

Every coefficient of $F$ is integral because the columns of $P$
pass that finite bank. The first $N$ taps of $H$ agree with $V$.
The equation accepts $P$ forever since $HP=F$, and already has
the specified head lattice and boundary. The recurrence proves
agreement at **every** length. Zero characters give the empty bank.
This proves 2 and achieves minimum formal and rational width because
the lower bound at $N$ has been met. A right-fraction realization
stores at most $m\max(M,\deg P)$ scalar delays. It never tests
$P^{-1}x$ for integrality. Each retained output is necessary as a
channel at the certifying length, by minimality.

For a different solution one could append enough redundant checks
to expose delayed coefficients of $P^{-1}x$. Extending the finite
character rows themselves by zeros can be wrong. For instance
$P=2-t,M=0$ gives a half-test at one tick. Keeping it as a static
gain accepts $(2,0)$, whereas the required $1/(2-t)$ rejects it.
The construction completes the **product** by zeros.

## 4. What information does the tower retain?

### 4.1. A decision procedure for inclusion

Given two verified descriptions $(P,K_M)$ and $(Q,L_J)$ on the
same ordered inputs, put $a=\max(M,J)$. Then

```math
(\forall N,\ K_N\subseteq L_N)
\iff K_a\subseteq L_a\quad\text{and}\quad
Q^{-1}P\in\mathrm{Mat}_m(S).
```

Necessity follows on infinite words from the basis theorem.
Conversely apply the decomposition in §3.2 at boundary $a$.
The $P$ columns pass all $L$ tests and so does the shifted boundary.
Below $a$ use leading zeros. For equality it is enough to add equality
of the boundary indices and growth ratios, by finite index and the
same pullback. This is a decision procedure without a canonical
choice of polynomial basis.

To test a rational entry, cancel the gcd of integer numerator and
denominator **including content**. The resulting denominator must
have constant $\pm1$, which also suffices by recursive inversion.
Indeed a prime dividing the denominator content would divide the
numerator by integrality. For the remaining primitive denominator
$b$, a cleared polynomial Bézout identity would put $c/b$ in $S$
for some nonzero integer $c$. If $p$ divides $b(0)$, reduction at
zero forces $p\mid c$. Reduction of the whole product modulo $p$
forces $c/b$ zero there since $b$ survives and the series ring
over the residue field is a domain. Divide by $p$ and repeat,
an impossibility.

```pycon
>>> immediate = BlockBehavior((L,), eye(0))
>>> immediate.contained_in(task), task.contained_in(immediate)
(True, False)
>>> other = BlockBehavior((L, L*diag(1, -2)), K)
>>> task.equivalent(other), task == other
(True, False)

```

The first two specifications have the very same infinite accepted
module. The final pair differs by a series unit matrix on the right.
The equality test does not require the inverse change to be polynomial.

### 4.2. A two-port obstruction invisible to scalar annihilators

Let $g=\sum_{j\ge1}t^{j!}$. Observe one formal row
$(u-gv)/2$. The first image at **every** horizon is
$2\mathbb Z\oplus\mathbb Z$. The infinite basis is

```math
F=\begin{pmatrix}2&g\cr 0&1\end{pmatrix},\qquad \det F=2 .
```

Every column of $2I$ passes. Thus even a constant scalar annihilator
of all the character groups, a polynomial determinant, width one
and a stable first image together do **not** imply rational
realizability. A polynomial basis would have a column $(u,v)$
with odd constant $v_0$. Reducing modulo two would give
$\bar g=\bar u/\bar v$. Coefficients of such a rational series over
a finite field are eventually periodic by the finite recurrence
state, impossible for the factorial gaps. This is a matrix obstruction
to substituting a common annihilator for the generator in DSP III.

[Menken and Aşan, Example 2, p. 245](https://www.ejpam.com/ejpam/article/download/1854/297#page=7)
use the same series with $t=x^{-1}$. For the periodicity implication
over the two-element field see [Hou, López-Permouth and Parra-Avila,
§2, Theorem 2.1](https://doi.org/10.1016/j.jpaa.2008.11.011).
Here the odd constant coefficient in the second input is what would
force the series to be rational after reduction.

Every finite window does have a rational solution. Replace $g$ by
its truncation. For **any** input prefix bound this fits exactly
the same entire family through that bound. Even among rational
solutions an arbitrary late first departure is possible by adding
one later term. Thus a black box without further promises cannot
identify the tower or decide existence from finitely many windows.

```pycon
>>> from math import factorial
>>> from lattice_filtration_equations.block_equations import from_fraction
>>> def finite_fit(n):
...     lags = {factorial(j) for j in range(1, n) if factorial(j) < n}
...     return from_fraction(tuple(Matrix([[int(i == 0), -int(i in lags)]])
...                                for i in range(n)), (2,))
>>> early = BlockBehavior.from_equation(finite_fit(3))
>>> late = BlockBehavior.from_equation(finite_fit(7))
>>> early.channels, late.channels, early.lattice(6) == late.lattice(6)
(1, 1, True)
>>> early.equivalent(late), early.lattice(7) == late.lattice(7)
(False, False)

```

A stronger finite-window impossibility persists with two inputs.
Ignore the second port and use the [DSP III lacunary windows](stream-equations.md).
One channel and one register suffice separately for each length.
A uniform rational bank on both inputs would still be rational
after setting the second input to zero, contradicting the scalar
obstruction. This also separates finite fitting from uniform synthesis.

### 4.3. How many ticks under a finite impulse response promise?

Suppose all taps beyond lag $h$ vanish and a positive integer $q$
clears every tap denominator. Set $e=\max_{p\mid q}v_p(q)$, with
$e=0$ for $q=1$. Independently of the number of outputs, put

```math
M=emh,\qquad N=M+1 .
```

**Finite test.** The first image has stabilized by $N$. There
are accepted basis columns of degree at most $M$. Inclusion of two
towers under these same bounds holds iff it holds at length $N$.
In particular one lattice identifies the entire tower within this
class. For reconstruction one could even enumerate candidate rows
modulo $q$, keeping all rows whose length $N$ tests vanish on the
given lattice. Their stack has exactly that lattice since it includes
the original rows modulo integral taps.

**Proof.** For each exact prime power $p^a$ in $q$, test the cleared
outputs modulo $p^a$. Starting at zero, keep the last $h$ input
blocks modulo $p^a$, padding on the left. The reachable queues of
accepted words of length $k$ form a subgroup of
$(\mathbb Z/p^a)^{mh}$. Prepending zero gives an ascending chain.
To advance, append any block passing the current output test and
drop the oldest block. This fixed transition preserves equality,
so until stabilization each step increases the base $p$ logarithm
of the group order by at least one. Its upper bound is $amh$.
The Chinese remainder theorem on input words assembles the separate
queues modulo $q$ at each length. Thus the queue groups agree at
$M$ and $N$.

From any accepted word at $N$ subtract a shorter accepted word of
length $M$ with the same final queue, delayed by one tick. This
preserves the head. All remaining inputs in the queue vanish modulo
$q$, so the difference extends by zeros forever. This proves both
head stabilization and the polynomial bound. For inclusion apply
the same argument to the **stack** of both banks, whose tower is
the intersection. If the intersection agrees with the first tower
at $N$, it agrees below by leading zeros. Above $N$ subtract a
permanent stack witness matching the head of the longer word, then
use exact pullback and induction on the shorter tail.

**Which finite test?** [Willems, Definition II.4 and Proposition II.6](https://homes.esat.kuleuven.be/~sistawww/smc/jwillems/Articles/JournalArticles/1991.4.pdf#page=4)
tests membership of a trajectory using all windows of a given length.
[Kuijper, Pinto and Polderman, Example 3.1 and Theorem 3.1](https://mathweb.ucsd.edu/~helton/MTNSHISTORY/CONTENTS/2006KYOTO/CONFERENCEWEBSITE/papers/0466.pdf#page=4)
compare kernels of polynomial shift operators on one-sided trajectories
over prime-power residue rings. Here only the readings through the last
tick are tested. Under the stated FIR bounds, agreement on all words
of length $N$ implies agreement at every length, even when some
accepted words have no accepted extension.

**Sharpness for heads.** For $h\ge1$ and $q\ne1$, choose $p^a$
with $a=e$. Use the following rows with a single common divisor
$p^a$.

```math
\frac{x_{i+1}+t^h x_i}{p^a}\quad(1\le i\lt m),\qquad
\frac{p x_1+t^h x_m}{p^a}.
```

Modulo $p^a$ the first rows force $x_i=(-t^h)^{i-1}x_1$. Writing
$u_k$ for sample $k$ of $x_1$, the last row requires
$p u_k=(-1)^m u_{k-mh}$, with negative samples zero.
Through length $amh$ take $u_{jmh}=(-1)^{mj}p^{a-1-j}$ for
$0\le j\lt a$ and zero elsewhere. One more tick forces
$u_0=(-1)^{ma}p^a u_{amh}=0$ modulo $p^a$, excluding this head.
When $a=1$, deleting the last row also gives two banks agreeing
through $mh$ and differing at the next tick.

For two inputs, lag one and halves, the first row of the next
equation looks redundant through tick two. At tick three it rejects
the word below while the second row still passes.

```pycon
>>> from lattice_filtration_equations.block_inverse import fir_test_horizon
>>> from lattice_filtration_equations.block_characters import postmix
>>> trap = from_fraction((diag(0, 1), Matrix([[0, 1], [1, 0]])), (2,))
>>> n = fir_test_horizon(2, 1, 2)
>>> n, postmix(trap.observation(2), 2).tolist(), postmix(trap.observation(n), 2).rows
(3, [[0, 1]], 2)
>>> [tuple(y) for y in trap.run([(1, 0), (0, 1), (0, 0)]).outputs]
[(0, 0), (0, 1), (1/2, 0)]

```

The [binary test](../tests/test_block_inverse.py) enumerates all
256 ordered two-row banks of this size with taps zero or one half.
Truth tables on 64 words give 21 distinct embedded domains. One
accepts all words, twelve require one observed channel and eight
require two. The [width theorem](block-characters.md) supplies the
lower bounds against arbitrary rational solutions.

## 5. When can an arithmetic rewrite be started?

A tower describes tests on drives. [DSP IV](arithmetic-rewrites.md)
uses a different guard, the set of **initial states** that survive
a sequence of changes of coordinates. To use the guard after running
an equation we need the terminal states of allowed histories.

For the state recurrence of §1 at zero start let $x_i$ be integral
and require $s_N$ integral. Optionally require every public reading
integral. One can also replace $B,D$ by $BL,DL$ for a fixed integral
input basis $L$. Write $r$ for state dimension. The finite-horizon
[stacked calculation](block-equations.md) computes the terminal group
by imposing all requested tests on the input word. These terminal
groups increase by prepending zero and must stabilize in $\mathbb Z^r$.
How can the computation **know** when to stop without mistaking
terminal integrality for a test at every tick?

**Uniform denominator lemma.** Take $d\gt0$ clearing $A,B$ after
the input substitution and let $c$ be the positive content of
$\det(d(tI-A))$. For every such trajectory **all** intermediate
states belong to $c^{-1}\mathbb Z^r$, regardless of length.

**Proof.** Reverse the order of the pre-update states and inputs
in this calculation only. Put $Z=\sum_{i=0}^{N-1}s_{N-1-i}t^i$
and similarly $X$ for the inputs. The recurrence telescopes to

```math
d(tI-A)Z=d B X-d s_N
```

since $s_0=0$. Multiplying by the adjugate shows that the determinant
times $Z$ is integral polynomial. Divide the determinant by its
content. Multiplication by this primitive polynomial cannot hide a
denominator in $cZ$. Otherwise clear a least common denominator
and reduce modulo any prime dividing it. The primitive factor and
some cleared coordinate both survive, contrary to their product
vanishing. This is the content argument of Gauss's lemma.
The bound may be far from sharp.

**Effective stopping (H39).** Start with $G_0=0$. From $G_k$ take
all next states $A z+B x$ with $z\in G_k$ and integral $x$, imposing
the requested output guard $Cz+D x$ at this step if present. Retain
only next states in $c^{-1}\mathbb Z^r$. This is an integral
preimage and a column image in scaled coordinates. By induction the
group is exactly the set reached by histories confined to this grid.
By the lemma its intersection with $\mathbb Z^r$ is **exactly** the
requested terminal group at every length. The $G_k$ increase in a
fixed finitely generated group. One equality of these grid groups
certifies permanence by the fixed transition, so the algorithm
terminates. Use $c=1$ directly for wholly integral histories. With
no terminal test the lemma need not apply. The
[restricted characteristic polynomial criterion](block-equations.md)
answers that separate question.

```pycon
>>> from lattice_filtration_equations.block_equations import StateEquation
>>> q = StateEquation(Matrix([[0, 3], [-2, 1]])/2, Matrix([[1], [-1]])/6,
...                   Matrix([[-1,-2]])/2, [[0]])
>>> full, strict = terminal_reach(q), terminal_reach(q, internal=True)
>>> full.scale, full.cutoff, full.lattice(2).tolist()
(18, 2, [[1, 0], [0, 1]])
>>> strict.lattice(100).tolist()
[[3, 2], [0, 1]]
>>> q.reachable_grid(4, terminal=True) == full.lattice(4)
True

```

The two-tick integral state $(1,0)$ witnesses the difference. It
comes from inputs $(-2,3)$, passing through $(-1/3,1/3)$.
For a fixed route in physical source coordinates test containment
of the stabilized terminal generators in its guard. This proves
feasibility for every allowed history of every length. To require a
route chosen **per state**, a union of guards may be necessary.
To split a state, use the [additive program](additive-rewrites.md).
None of these guards requires future states to remain integral.
A sufficient certificate for indefinite closure under all drives
in a fixed input lattice is invariance of the permitted state
lattice under $A$ and containment of the image of the input lattice
under $B$. For a subgroup of allowed states including zero these
are also necessary, by setting one argument at a time to zero.

## 6. Which questions have been settled?

| Problem | Answer in this grammar |
| --- | --- |
| Recover numerical outputs | A finite strict block Hankel calculation minimizes numerical state from a known realization. Integrality alone loses even the gain sign. |
| Recover an equation from tests | Sections 2–4 prove H25–H30 with the width qualification for H26. The witness and one boundary suffice. Supplied rational presentations admit a terminating reconstruction. |
| Compute indices | H31 holds. The finite image, determinantal growth constant and embedded domain answer different questions. [Transposition](block-characters.md) can preserve every index and Smith group while changing minimum width. |
| Minimize observations and state | H32 is false with free integral output mixing. A reversible integral change followed by deleting rows achieves minimum width from **any** rational realization, hence also from an arithmetic register minimizer. Finding that minimizer is a further problem. |
| Infer the canonical filtration | H33 holds. A two-port two-tick example has mixed-time directions, despite strictly increasing projected block indices. |
| Transform an initialized realization | H34–H37 hold for the [specified graphs](additive-rewrites.md). Local full routes are equivalent to the gcd test. Joint spanning modulo each prime is weaker and characterizes the sum. A uniform split need not commute with the clock. |
| Extract with arithmetic guards | H38 holds for fixed charts and the explicit serial and additive grammar. The greatest guards are computable. Nested recombination can strictly improve on flat route sums. |
| Decide stabilization | H39 holds in §5 and for the [separate untested-state problem](block-equations.md). A hidden mode can change the latter without changing the transfer. |
| Compare notions of equivalence | H40 holds. Gains $1/2,3/2$ on the first input agree on acceptance and disagree on readings. The observable diamond has identical transfers and a state outside every single-route domain. |

The earlier hypotheses retain their original scope in
[DSP II](filter-equations.md), [DSP III](stream-equations.md)
and [DSP IV](arithmetic-rewrites.md). In particular the scalar
chronological result does not become a theorem about block flags.
Prime-local sorting remains sufficient for both route identities
in the normalized swap graph. Only the implication from a join
to a gcd would fail in general. The
[executable replay](additive-rewrites.md) uses the actual DSP IV
three-section obstruction. It does not infer a transport from
arithmetic equality.

## 7. Evidence, literature and next experiments

The algebra above is a written proof. [Lean](../lean/LatticeFiltration/BlockInverse.lean)
checks the bounded-height argument in §4.3, the fixed-point and
splicing arguments for a difference-closed transition, coherent
lifts from a stable head, finite determination
and bijective series coordinates under the stated witness conditions.
The Noetherian argument, passage from polynomials to that transition,
construction of a linear basis action, and denominator bounds are
outside those Lean statements. [Tests](../tests/test_block_inverse.py)
solve coefficient equations by integer division, compare indices
with independently formed finite cokernels and maximal minors, check
compiled signals and compare terminal grids against direct full
history constraints. No finite sweep proves the uniform assertions.

**Lifting a finite solution.** [Rond (2006), Theorem 3.1](https://arxiv.org/pdf/math/0502045#page=5),
also stated in [Rond (2018), Theorem 3.32](https://journalofsingularities.com/volume17/rond.pdf#page=44),
applies to the linear system of §3.1 over the Noetherian ring
$\mathbb Z[t]$ with ideal $(t)$. Fix a rational presentation and let
$c_0$ be the constant for its matrix $R$. Take $c=1$ in the theorem.
Every polynomial input-output pair satisfying $Rz=0$ modulo
$t^{c_0+1}$ lifts to an exact polynomial solution with the same
constant block. Apply this to representatives of a basis of
$\Lambda_{c_0+1}$. Their input columns supply condition 3 of §3.
This gives existence for a known presentation. The residual algorithm
in §3.1 supplies a stopping test without a prior value of $c_0$.

**Other routes to necessity.** For $R=[U\mid -bI]$ the polynomial
syzygy module over $\mathbb Z[t]$ is finitely generated. By
[exactness of completion](https://stacks.math.columbia.edu/tag/00MB)
its $t$-adic completion is the kernel on series, hence every formal
solution pair can be matched at zero by a polynomial pair. This
uses exactness on finite modules, without claiming faithful flatness
over the whole polynomial ring. The colon argument and
[local Fitting calculation](block-characters.md) give another proof.
The fixed-size residual transition in §3.1 additionally gives
the stopping test and degree bound. Mathlib has
[AdicCompletion.map_exact](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/AdicCompletion/Exactness.html)
and [Nakayama results](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Nakayama.html).
The local development keeps its existing Lean standard-library policy.

**Comparison.** [Eilenberg's automata framework](https://katalog.bibliothek.kit.edu/bib/1138380)
and the [DSP III comparisons](stream-equation-neighbors.md) concern
finite representations of series. Here we invert observations of
subgroups of words, allowing the rational series itself to change.
[Rouchaleau and Sontag](https://sontaglab.org/FTPDIR/rouchaleau_sontag_minimal_realizations_noetherian_domains_jcss_1979.pdf)
show why field Hankel rank cannot simply be carried over to arbitrary
Noetherian rings for systems over those rings. Our registers remain
rational. [Forney's polynomial bases](https://doi.org/10.1137/0313029)
answer a different minimization question over a field. Here formal
unit changes can preserve every infinite accepted word yet a finite
boundary is indispensable. Compare the three accompanying sections
for graphical calculi, behavioral systems, partial maps, equality
saturation and canonical lattices. In the
[Hecke correspondence viewpoint](https://mat.uab.cat/~masdeu/research/notes/ModFormsDarmon.pdf#page=6)
one sums over sublattices of a given index. Our route sum is a
subgroup generated by contributions on a specified implementation
graph, with an explicit splitting of a state. No counting measure
or Hecke relation is inferred.

On 24 December 2026 the [upstream default](https://github.com/kummahiih/python-category-equations/tree/6f392ebdc70c21d07a80016ee78b831e5eac78aa)
was `master`. Comparing it with [the pin](https://github.com/kummahiih/python-category-equations/tree/77fe468c8b05159eb74de25540d649afc9f26395)
gave only eleven added README history lines. The
[actual product and structural reconstruction](stream-equation-neighbors.md)
still operate on exposed sets and frozen operations. The
[upstream Lean identity](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/lean/CategoryEquations.lean)
is about functions and products. Ordered signal interpretation,
polynomial elimination, integer tests and partial rewrite guards
are explicit extra structure. No claim of historical priority is made
for these combinations or the underlying mathematics.

**DSP VI.** First find a computable minimum arithmetic register
count. The [essential pole lower bounds](block-equations.md)
miss pure boundary delays, while a silent-future generator bound can
miss arbitrarily many essential degrees. Determine what data link
them. Then study how holding and decimation change these invariants.
Later compare minimum nested rewrite cost with the best flat cover,
including synchronized injection, metric and filtration constraints.
See the [continuation priorities](continuation-prompt.md).
