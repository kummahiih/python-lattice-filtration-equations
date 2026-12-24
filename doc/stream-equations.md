# DSP III — One category equation for every record length

[Sampled systems](examples/sampled-systems.md) · [DSP II](filter-equations.md) · [Literature and cost models](stream-equation-neighbors.md) · [Lean scope](../lean/README.md#dsp-iii--one-category-equation-for-every-record-length)

Suppose an observer returns one bit after each record. Did **every**
output of the equation stay integral? At each length we know exactly
which integer input words pass. We have lost the numerical readings,
the internal signals and even the number of output ports.

Can one finite equation explain all these answers? For compatible
families **yes exactly when the first sample divisors stay bounded and
some accepted integer polynomial starts with their eventual value.**
Acceptance of a polynomial means testing its coefficients followed by
zeros forever. A long run of identical divisors proves neither condition.

Here is a small inverse problem. The last sample must be even. All
earlier samples must be multiples of four. A gain of one half tests
evenness. A delayed quarter tests the other condition. Could one
more ingenious output do both?

```pycon
>>> from lattice_filtration_equations.delay_filtration import DelayLattice
>>> from lattice_filtration_equations.stream_synthesis import ArithmeticBehavior
>>> even = DelayLattice(((2,),))
>>> task = ArithmeticBehavior.from_window((4,), even)
>>> task.lattice(4).pivots, task.channels, task.registers
((4, 4, 4, 2), 2, 1)
>>> bank = task.synthesize()
>>> bank.numerators, bank.denominator
(((2,), (0, 1)), (4,))
>>> bank.run((4, 2))
((Fraction(2, 1), Fraction(1, 1)), (Fraction(0, 1), Fraction(1, 1)))
>>> task.accepts((4, 2)), task.accepts((4, 2, 0))
(True, False)

```

We supplied both the first window and the continuing rule, encoded
by 4. In §6 we prove the two lower bounds. In §7 we meet a family for
which **one register and one output suffice on every finite window**
but no finite rational equation suffices uniformly, with any number
of registers or outputs.

## 1. What is being solved?

Use one scalar input, finitely many ordered scalar outputs, exact
rational amplitudes, unit ticks, zero initial state and additive
linear gates. Cutting the incoming edges of the delays must leave an
acyclic graph. A delay reads its old value and commits only after the
tick. Arbitrary initial states matter for rewriting in §9. We test
all external outputs at all ticks, with unrestricted integer inputs
and no test on hidden registers. Write

```math
T_N:\mathbb Q^N\longrightarrow(\mathbb Q^s)^N,\qquad
K_N=\lbrace x\in\mathbb Z^N:T_N x\in(\mathbb Z^s)^N\rbrace .
```

### 1.1. From ports to a single equation

[StreamBank](../src/lattice_filtration_equations/stream_equations.py)
compiles integer polynomials in delay $t$, constant term first. The
unknown signal is $u$. Its old values feed both the loop and all
outputs. We require $B(0)\ne0$.

```math
B(t)u=x,\qquad y_i=A_i(t)u,\qquad
u_j=\frac{x_j-\sum_{k=1}^{j}B_k u_{j-k}}{B_0}.
```

Zero coefficients beyond each degree are understood. This gives
existence, uniqueness and agreement on every prefix by induction.
The same reasoning applies to guarded graphs by topologically
evaluating one tick given its state. Agreement on a prefix includes
the state at its end. Restarting there with that state gives the
suffix. Restarting with zero may change it.

The actual upstream product connects every exposed source on the left
to every exposed sink on the right. The compiler shares **names** for
fan-out, uses distinct vertices for separate summands, takes the union
of the wiring terms and repairs exposures with edge-free terms using
`O` and discard. Multiplying two multiport terms would generally add
unwanted cross edges. Here is a fan-out in a repeated-pole realization.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.stream_equations import StreamBank
>>> from lattice_filtration_equations.filter_equations import C, cascade, evaluated
>>> from lattice_filtration_equations import saturate
>>> pair = StreamBank(((1,),), (4, -4, 1))
>>> fork = C('u')*C('d1') + C('u')*C('y0.t0')
>>> evaluated(fork) <= pair.circuit.edges
True
>>> rewrite = saturate(fork, mode="plain", max_rounds=3)
>>> rewrite.original_cost, rewrite.cost, rewrite.verify()
(7, 4, True)
>>> pair.impulse(4)
((Fraction(1, 4), Fraction(1, 4), Fraction(3, 16), Fraction(1, 8)),)
>>> pair.certifies(cascade(F(1, 2), F(1, 2)))
True

```

The bounded e-graph extracts a cheaper spelling while checking
contextual equality, including literal dispatch and connector identity.
Upstream graph equality alone need not survive substitution. The
cascade check allows a different graph. It verifies ordered **numerical
outputs** at zero start by a finite polynomial identity. Neither test
establishes a grid bijection. Upstream `+` is idempotent union, `-`
discards and `*` wires. Sample addition, signed gains, clock and state
belong to the [typed interpreter](../src/lattice_filtration_equations/filter_equations.py).
See the [comparison with upstream](stream-equation-neighbors.md).

### 1.2. Numerical reconstruction

Prefix commutation of the $T_N$ is necessary and sufficient for one
causal map on streams. Each coordinate is defined by any prefix long
enough to contain it. For time invariance of linear maps also require commutation with
leading zero, delaying all outputs together. Each impulse column is
then a translated first column, so the solutions are exactly convolutions
by a column $h$ of formal rational-coefficient series. Conversely every
such convolution satisfies both conditions. A gain alternating between
1 and 2 is causal and violates the shift test. A trailing zero leaves
past readings fixed but exposes a further response.

For rational linear systems the following conditions are equivalent.

1. One finite guarded decorated category term works at all lengths.
2. There is a finite-dimensional time-invariant linear state realization.
3. The column has a common rational transfer presentation $A/B$.
4. The coefficients satisfy one linear recurrence from some point on.
5. The block Hankel matrix $`(h_{i+j+1})_{i,j\ge0}`$ has finite rank.

Collect the delay values as state. Conversely a matrix update uses
one cell per state, copies, gains and sums. With pre-update state
and feedthrough $E$ the transfer is

```math
E+tC(I-tF)^{-1}G.
```

The adjugate bounds the degrees of the common numerator and denominator
by the state dimension. After clearing coefficients and cancelling
the joint gcd in $\mathbb Z[t]$, including content, these bounds remain.
Conversely the shared delay line of §1.1 uses precisely the maximum
degree. Thus this degree is the minimum numerical register count.
Multiplication by $B$ gives the recurrence and conversely. Finally the
span of the Hankel columns is closed under deleting the first block.
Use this shift as state transition, inject the first column and read
the first block, with separate feedthrough $h_0$. Every state is
reachable by linear combinations of past impulses and zero future
output detects the zero state. Any realization factors the Hankel map
through its reachable states modulo the unobservable subspace. This
also proves the rank formula and explains the offset by one.

Two columns of degree at most $r$ agreeing through coefficient $2r$
agree identically by cross multiplication. `from_impulse` solves the
simultaneous recurrence equations, fixing denominator constant 1.
`certifies` uses the sum of the two degree bounds. These are bounded
**numerical** identification tests.

```pycon
>>> StreamBank.from_impulse(pair.impulse(5), 2) == pair
True
>>> compressed = StreamBank(((1,),), (2, 0, 0, 0, -2))
>>> half = StreamBank(((1,),), (2,))
>>> compressed.same_transfer(half)
False
>>> behavior = ArithmeticBehavior.from_bank
>>> behavior(compressed) == behavior(half)
True
>>> compressed.registers, behavior(compressed).registers
(4, 0)

```

Replace 4 by any positive delay. The running sum on each residue
class is integral exactly when its successive differences are.
Arithmetic minimization can forget arbitrarily many numerical states.

## 2. Which finite answers are compatible?

Let the given $K_n$ be full subgroups of $\mathbb Z^n$ and let $K_0$
contain the empty word. Write $\pi$ for dropping the last letter.
The precise tests for a compatible tower are

```math
\pi K_{n+1}\subseteq K_n,\qquad
(0,x)\in K_{n+1}\ \Longleftrightarrow\ x\in K_n.
```

They imply delay stability by prefix restriction followed by a
leading zero. Conversely, given the leading-zero law, applying delay
to a longer word proves prefix inclusion. These laws are necessary
for the equations above. Prefix inclusion can be strict. For $t/2$
the word (1) passes and **no** next letter works. For $1/(2-t)$ the
word (2) passes, (2,0) fails and (2,−1) passes. Even surjective
restriction need not permit trailing zeros. Prefix inclusion alone
allows a gain of one half on the first tick only, violating the
leading-zero law.

Let $d_n$ generate the first-coordinate image of $K_n$ positively,
for $n\ge1$. Leading zero identifies the kernel with $K_{n-1}$.
Lifting one first coordinate and subtracting multiples gives

```math
d_n\mid d_{n+1},\qquad
[\mathbb Z^n:K_n]=\prod_{j=1}^n d_j,\qquad
\text{chronological pivots}=(d_n,d_{n-1},\ldots,d_1).
```

The first assertion uses prefix inclusion. Conversely any divisibility
chain occurs, by taking the diagonal lattices on the right. An arbitrary
causal nonlinear observer can report 0 on an accepted prefix and
one half otherwise, so prefix inclusion alone suffices there. This
lookup construction supplies no finite linear implementation.

### 2.1. Characters that survive a change of horizon

Let $W_n=K_n^\ast/\mathbb Z^n$ with the dot product modulo one.
Write $J_n=D_n^{\mathsf T}$ for adjoint delay. Restriction of a
character to leading-zero words drops its **first** entry. This map
onto $W_{n-1}$ is surjective. Given a short character $v$ and a first
pivot lift $(d_n,a)$, choose first entry $-va/d_n$. Every word is
a multiple of that lift plus a leading-zero word. Padding a short
character on the right with zero comes from prefix restriction. Thus

```math
J_n W_n=\mathrm{pad}(W_{n-1}),\qquad
Q_n=W_n/J_nW_n,\qquad |Q_n|=d_n.
```

Dropping the first coordinate commutes with adjoint delay across
lengths, hence induces surjections $Q_{n+1}\to Q_n$. In **tap order**
(reverse each row) this is just truncation and $J$ is multiplication
by $t$. Confusing these orientations would reverse the lifting problem.

The [finite duality argument](delay-filtration.md) gives the minimum
output count $c_n$ as the number of nonunit Smith factors of $Q_n$.
A channel supplies its last row and all shifts. Those rows must
generate the full annihilator by perfect finite duality. Generation
modulo $J$ suffices by nilpotence. Even a time-varying causal linear
bank needs $c_n$ outputs at tick $n$, since all earlier tests lie in
the padded subgroup. The counts never decrease.

**Uniform formal synthesis.** The minimum number of channels with
arbitrary rational impulse sequences is $\sup_n c_n$. If finite, say
$k$, take the finite set of all exact terminal $k$-tuples modulo one
at each length, padding with zero channels. Dropping first coordinates
takes a solution to a solution by the leading-zero test. A finitely
branching tree with nodes at every depth has an infinite branch.
Lift each tap to a rational representative. These coherent rows give
one convolution bank. This does not require each chosen tuple to
extend. For infinite supremum, countably many channels suffice by
extending each individual finite character indefinitely via the
pivot lifts. The diagonal example $d_n=2^n$ needs $n$ channels at
length $n$, since each new tap coordinate contributes a factor two
to $Q_n$.

[StreamEquations.lean](../lean/LatticeFiltration/StreamEquations.lean)
makes the pairing, separation, adjoint image and uniform finite-width
argument precise using triangular data. The Smith formula uses the
written finite group argument. Finite width leaves the recurrence
question open.

More generally, with only prefix inclusion, take the quotient by
padded characters in place of $J_n W_n$. Choosing generator lifts
independently at each tick attains the time-varying linear bound by
induction. With both compatibility laws the one-bit nonlinear test
itself commutes with delay, even for the unbounded diagonal example.

## 3. Recovering a denominator from the accepted streams

Use the ring $S=\mathbb Z[[t]]$ with oldest samples first. The
accepted infinite streams form the ideal

```math
K_\infty=\lbrace x\in S:\ x\bmod t^n\in K_n\text{ for every }n\rbrace .
```

Every truncated product is a finite integer combination of delays.
This proves the ideal assertion without putting a topology on signal
amplitudes. The $K_n$ may contain extra words with **finite** life.

**First-coordinate theorem.** If the $d_n$ are unbounded,
$K_\infty=0$. Otherwise write $d_n=b$ for $n\gt m$. There exists
$F\in K_\infty$ with $F(0)=b$, and every such $F$ generates
$K_\infty$ over $S$. A series with constant $b$ belongs to this ideal
exactly when it is such a generator.

**Proof.** An infinite word must start with a multiple of all $d_n$.
In the unbounded case peel leading zeros indefinitely. In the bounded
case project $K_{r+k}$ onto its first $k$ samples. Its index is
$d_{r+k}\cdots d_{r+1}$ by the triangular basis. For fixed $k$ these
images decrease and have constant index $b^k$ once $r\ge m$, so they
are equal there. The stable images project **onto** one another by
using the same sufficiently long source for both. Start with $b$ and
choose successive lifts. For any accepted stream subtract a multiple
of this $F$ to kill the first coefficient, remove the leading zero
and repeat. Each coefficient of the resulting series product is fixed
after finitely many steps. This proves generation. Two generators
with the same constant differ by a unit with constant 1.

There is also a finite recurrence. If $B$ is any accepted stream with
$B_0=b$ and $n\ge m$, then

```math
x\in K_{n+1}\ \Longleftrightarrow\
b\mid x_0\quad\text{and}\quad
\frac{x-(x_0/b)B}{t}\bmod t^n\in K_n .
```

After the exact division of $x_0$, the leading-zero law proves both
directions. Below $m$ just prepend zeros to test at $m$. Thus $B$ and
**one** boundary lattice $K_m$ determine the whole tower. On infinite
words divisibility at every step suffices, since subtracting multiples
of $B$ and restoring zeros works back to the empty word for any finite
prefix. [StreamDenominator.lean](../lean/LatticeFiltration/StreamDenominator.lean)
proves the recurrence, agreement and infinite test given the witness
hypotheses. The stable-image construction is a written proof.

For instance $1/2$ and $t/2$ both accept exactly the even infinite
streams. Only the latter lets a final odd sample pass. Solving an
equation only on infinite accepted streams discards its boundary test.

## 4. A finite presentation for all the channels

First take **any** integer polynomial presentation, possibly redundant.
Let $S_n=\mathbb Z[t]/(t^n)$ and

```math
R_n=S_n/(B),\qquad I_n=(B,A_1,\ldots,A_s)\subseteq S_n.
```

The truncated matrix for $B$ is triangular with diagonal $B_0$,
injective over the integers and invertible over the rationals. Thus
$|R_n|=|B_0|^n$. The accepted words modulo $B$ are exactly the common
annihilator of the images of all the $A_i$. In particular the input
quotient is isomorphic to the image of
$`x\mapsto (A_1x,\ldots,A_s x)`$ on $R_n$.

**Index theorem.** Even for several outputs the correction is a
single quotient, with no product of separate scalar corrections.

```math
[\mathbb Z^n:K_n]
=\frac{|B_0|^n}{|S_n/I_n|}
=\frac{|B_0|^n}{|\mathbb Z[t]/(B,A_1,\ldots,A_s,t^n)|}.
```

**Proof.** The following symmetric pairing into $\mathbb Q/\mathbb Z$
is well defined on $R_n$ because adding multiples of $B$ changes the
coefficient by an integer.

```math
\langle u,v\rangle_B=[t^{n-1}]\frac{uv}{B}\pmod{\mathbb Z}.
```

Testing against $1,t,\ldots,t^{n-1}$ reads all coefficients of $u/B$
in reverse. Vanishing means $u\in BS_n$. Hence the pairing is perfect
by finite duality. Multiplication is self-adjoint. Testing a word
against the entire ideal $I_n/(B)$ therefore gives exactly the common
annihilator, of size $|S_n/I_n|$. This proves the formula. For a single
channel it is also kernel-image counting for multiplication by $A$.
For several channels the scalar kernel sizes cannot simply be multiplied.

For the calculation with matrices let $H$ have columns forming a basis
of $I_n$, let $P$ reverse coordinates and write $B_n=B(D_n)$. The
polar lattice of $H$ has basis $B_n P H^{-\mathsf T}$ because its
test matrix is $H^{\mathsf T}P B_n^{-1}$. The same formula converts
$K_n$ back to $I_n$ by perfect pairing. This uses the **embedded**
column lattice, not just its elementary divisors. In tap order $W_n$
is $I_n/(B)$ via $a\mapsto a/B$ modulo integral coefficients.

```pycon
>>> from lattice_filtration_equations.stream_synthesis import index_pair
>>> index_pair(bank, 2), bank.observe(2).integral_source().index
((8, 2), 8)
>>> [index_pair(StreamBank((a,), (4,)), 2)[0] for a in bank.numerators]
[4, 4]
>>> two = StreamBank(((2,),), (6, -5, 1))
>>> [index_pair(two, n) for n in range(1, 5)]
[(3, 2), (18, 2), (108, 2), (648, 2)]
>>> behavior(two).lattice(4).pivots, behavior(pair).lattice(4).pivots
((6, 6, 6, 3), (4, 4, 4, 4))

```

The latter two computations use the poles one half and one third,
then one half twice. They concern the common **output**, irrespective
of which internal ports happen to be integral.

### 4.1. The first plateau is a certificate for a known presentation

Put $I=(B,A_1,\ldots,A_s)$ in $S$. Here $I_n$ is its reduction.
Set $e_n=|S_n/I_n|$, including $e_0=1$. The quotient maps are onto.
Equality $e_{m+1}=e_m$ says exactly that $t^m$ vanishes modulo
$I+(t^{m+1})$. Thus $t^m(1-tf)\in I$ for some $f\in S$. The second
factor is a unit. Consequently $t^m\in I$ and the correction stays
constant forever. An isolated equality of two **pivots** does not
give this certificate.

Such a plateau always occurs for a jointly reduced presentation.
A polynomial Bézout identity over $\mathbb Q[t]$, cleared of
denominators, puts a nonzero integer $c$ in $I$. For each prime
power $p^a$ exactly dividing $c$, at least one of the polynomials
is nonzero modulo $p$ by joint content cancellation. If its first
nonzero degree there is $j$, the remaining factor after $t^j$ is a
unit over the residue field. Thus $t^j\in I+pS$ and $t^{aj}\in I+p^a S$.
Take the largest of these exponents, or zero for a unit $c$.
The Chinese remainder theorem in $S/I$ gives the required power of
$t$ in $I$. This is a termination proof, with no chosen search cap.

The eventual pivot is therefore $|B_0|$ by the index theorem.
Cancelling a common polynomial $G$ removes exactly $|G_0|^n$ from
both numerator and correction. For example

```pycon
>>> redundant = StreamBank(((2, -1),), (4, -2))
>>> redundant.same_transfer(half), index_pair(redundant, 4), index_pair(half, 4)
(True, (16, 16), (16, 1))

```

## 5. The uniform inverse theorem

For a compatible tower the following are equivalent.

1. One finite guarded rational category equation has exactly these tests.
2. There is a rational transfer bank with this arithmetic behavior.
3. The first pivots stabilize to $b$ and $K_\infty$ contains an integer
   polynomial $B$ with $B_0=b$.
4. There is an integer polynomial $B$ with $B_0\gt0$ annihilating the
   characters in tap order at every length, with
   $`B_0^n/|W_n|`$ bounded independently of $n$.

Equivalently in (3), the ideal of §3 must have a **nonzero** polynomial
generator. This is stronger than finite generation over the power
series ring.

**Proof.** Section 1 identifies (1) and (2). Joint reduction and §4
prove (3) from (2) since the denominator itself gives integral outputs.
For (3) and (4), $B$ belongs to every $K_n$ after truncation iff it
kills $W_n$ in tap order. Indeed the final coefficient pairing
vanishes on all shifts, so all coefficients vanish modulo one.
Thus $d_n\mid B_0$. The correction in (4) is the product of the
positive integers $B_0/d_j$ for $j\le n$. Boundedness is exactly
eventual equality $d_j=B_0$.

For sufficiency choose $m$ with $d_n=b$ for $n\gt m$. Take the polar
of $K_m$ in §4 to obtain $I_m$ containing $(B)$, an ideal since $K_m$
is delay stable. Lift a column basis of $I_m$ as polynomials of degree
below $m$ and add $t^m$. Use these as numerators over $B$. For $m=0$
just take numerator 1. This bank agrees at $m$ by double polarity,
and below $m$ by leading zeros. Its numerator ideal contains $t^m$,
so §4 gives first pivot $b$ at every longer length. It accepts $B$
itself. The recurrence of §3 proves agreement everywhere. This
constructs an actual solution of the inverse problem.

### 5.1. Exact comparison of two rational banks

After joint cancellation make $B_0$ positive and strip every irreducible
integer polynomial factor with constant $\pm1$. These factors and their
inverses are integral series, so multiplying all outputs by them
preserves the tests in both directions. The original and stripped
denominators generate the same ideal of $S$. Keep integer content.

**Uniqueness.** Two such stripped denominators for the same tower
generate $K_\infty$ by §3. They are associates in $S$. Divide both
by their gcd in $\mathbb Z[t]$ to get coprime associates $P,Q$ in
$S$, coprime here referring to their polynomial gcd. No prime can
divide the content of $P$, since it would also divide $Q$. By cleared
Bézout, $P$ divides a nonzero integer in $S$. Cancel each prime of
that integer from the other factor, reducing modulo the prime and
using that the series ring over a field is a domain. Hence $P$ is
a unit. The same holds for $Q$. All their irreducible factors would
have unit constant, so stripping and the sign convention force the
original stripped denominators to agree.

With this denominator fixed, §4 recovers the ideal modulo each
$t^n$. Store just the column Hermite basis at the **least** $m$ with
$t^m\in I$. The ideal is its full preimage. Thus equality of
`ArithmeticBehavior` objects decides arithmetic equivalence at **all**
lengths. Equivalently compare the stripped denominators and the
lattices at the larger of the two cutoffs. The zero-length test is
vacuous. A single observed window cannot certify the promise on its
own. `from_window` constructs the unique extension **under** the
denominator and immediate subsequent pivot promise.

```pycon
>>> from lattice_filtration_equations.stream_synthesis import compatible
>>> code = behavior(two)
>>> compatible(code.lattice(3), code.lattice(4))
True
>>> ArithmeticBehavior.from_window(two.denominator, code.lattice(1)) == code
True
>>> behavior(half) == behavior(StreamBank(((0, 1),), (2,)))
False

```

If the task only supplies an oracle returning successive lattices,
(3) is a mathematical criterion, not a finite stopping rule. In
contrast `from_bank` has the termination proof of §4.1.

## 6. Can minimum width and minimum state be attained together?

Yes, in the scalar-input grammar here. Use the stripped denominator
$B$ and the finite-index ideal of §5.1. In tap order, the quotient giving
the minimum channels at length $n$ is

```math
Q_n\simeq \frac{I+(t^n)}{(B)+tI+(t^n)}.
```

This follows by taking the preimage of the adjoint image under
$a\mapsto a/B$ and reducing modulo $t^n$. At short lengths one must
reduce the numerator ideal too. For example $I=(2,t^3)$ does not
contain $t$. From $n=m+1$ onward, $t^n\in tI$, so these
quotients are **identical** from $m+1$ onward. Denote the stable one
by $Q$. Any polynomial lifts of additive generators of $Q$ give
uniform channels over $B$. Their classes generate every $Q_n$ and
nilpotent lifting generates every $W_n$. Conversely every solution
must meet the finite lower bounds. In particular

```math
\min\text{ rational channels}
=\min\text{ formal channels}=\sup_n c_n=c_{m+1}
\quad\text{for rationally realizable families}.
```

In the opening example $I=(2,t)$ and $B=4$. Modulo $(4)+tI$ the
classes of 2 and $t$ are independent of order two. One channel
cannot work, even though it suffices at length one. This also shows
why using only the cardinality 4 of $Q$ would give an ambiguous answer.

**Register theorem.** Let $d$ be the least nonnegative integer for
which the polynomials in $I$ of degree at most $d$ map onto $Q$.
It exists with $d\le m$ by truncation. Then

```math
\min\text{ arithmetic registers}=\max(\deg B,d).
```

*Lower bound.* Reduce any competing bank jointly. By uniqueness its
denominator is $BU$ for a polynomial $U$ with unit constant. Multiply
the outputs by $U$. This changes no tests and leaves the numerator
degrees unchanged. Over $B$ its numerators must generate $Q$ and
belong to $I$, by double polarity. The numerical degree bound of §1
applied **before** the unit removal now gives both lower bounds.

*Construction.* The short polynomials form an additive subgroup.
At degree $d$ take lifts of a minimum generating set of $Q$ within
this subgroup. Use those polynomials over $B$ in the shared line of
§1. Both optima hold simultaneously. The whole grid uses zero tests
and zero registers, represented by `None`.

[The algorithm](../src/lattice_filtration_equations/stream_synthesis.py)
works in dimension $m+1$. Compute upper column Hermite bases for $I$
and $(B)+tI$ there. For each degree take the first $d+1$ columns of
the former and check whether adjoining them to the latter generates
the full ideal. Upper triangularity identifies each short sublattice
by precisely these initial columns, since each later column has a
distinct later pivot. In the first successful degree take the Smith
decomposition of the short relation basis in the short ideal basis.
The inverse left transform supplies the numerator lifts. This avoids
searching over rational gains or guessing a numerical realization.

```pycon
>>> skew = behavior(StreamBank(((2, -1),), (8,)))
>>> len(skew.ideal), skew.registers, skew.channels
(3, 1, 1)
>>> skew == behavior(skew.synthesize())
True
>>> delayed = behavior(StreamBank(((0, 0, 0, 1),), (2,)))
>>> len(delayed.ideal), delayed.registers, delayed.channels
(3, 3, 1)
>>> from lattice_filtration_equations.egraph import expression_cost
>>> [(sum(g.kind == "gain" for g in c.gates.values()), expression_cost(c.term),
...   pair.certifies(c)) for c in (pair.circuit, pair.one_gain())]
[(4, 63, True), (1, 120, True)]

```

The cutoff is neither the register count nor an estimate of syntax
cost. These last two terms realize the **same numerical column** with
two delays. The direct form includes a gain by one. With free addition
and copying, [one signed gain suffices](stream-equation-neighbors.md#3-how-many-gains-does-arithmetic-synthesis-cost)
even at minimum register count. The companion proves this and gives
a conflicting cost optimum when restricted to individual direct-form
taps. No global optimum for expression length, internal coefficient
size, robustness or number of additions is inferred.

### 6.1. How much can a later equation observe?

Identical accepted words are safe for this fixed observer. In general
connecting another equation can separate the implementations. Even
two integral gains 1 and 2 separate after a gain of one half. For a
fixed ordered interface, agreement under **every rational linear
downstream row** is exactly multiplication of the column by a common
rational series unit over $S$. A bypass carrying the original input
allows residual tests and recovers full numerical equality. See the
[proof and context restrictions](stream-equation-neighbors.md#2-exactly-what-can-a-downstream-test-recover).
This hierarchy concerns typed signal contexts. Upstream graph
substitution uses the separate contextual key.

### 6.2. Finite arithmetic memory

Think of the right language of a word as the set of all finite
continuations that pass, including the empty continuation. For a
rationally realizable family **there are finitely many right languages
exactly when the stripped denominator is constant**.

If $B=b$, a polynomial bank over $b$ needs only a finite window of
residues modulo $b$ and a rejection flag. Conversely, if $B$ is
nonconstant, no nonzero integer belongs to $BS$. Indeed remove the
content of $B$ and apply the prime cancellation argument of §5.1 to
its primitive part. Divisibility of an integer would make that part
a unit, contrary to stripping. Now the one-letter prefixes $kb$ for
integer $k$ have continuations given by the tails of $kB$. If two
had the same right language, subtract words with those same tails
at every length. A nonzero constant would be in $K_\infty=BS$.

The same dichotomy holds for a uniform bound on the denominators of
the numerical impulse coefficients of a given reduced bank. A common
bound gives a common multiple by taking the lcm, hence a nonzero
constant in $K_\infty$. Conversely a nonzero constant there clears
all impulse coefficients. In particular all coefficients are integral
iff the entire grid passes, equivalently $b=1$. The pole $1/2$ in
$1/(2-t)$ requires only one register but distinguishes infinitely
many arithmetic states. Evaluation at 2 identifies its input quotient
with $\mathbb Z/2^n\mathbb Z$, giving the ordinary binary residue
expansion. Replacing $2-t$ by $q-pt$ with coprime positive $p,q$
uses evaluation at $q/p$ modulo $q^n$, with $p$ invertible there.
The relation and the group order prove the identification.

## 7. A single register at every finite window can still fail

Here is a counterexample without a growth-rate obstruction. Define

```math
r_n=\sum_{k\ge1,\ k!\lt n}2^{k!},\qquad
K_n=\lbrace x:\ x(r_n)\equiv0\pmod{2^n}\rbrace .
```

Evaluation is onto via constants, has cyclic quotient of order $2^n$
and respects truncation because $r_{n+1}\equiv r_n\bmod 2^n$ and
$r_{n+1}^n$ vanishes modulo $2^n$. For $n\ge1$, $r_{n+1}$ contains
exactly one factor of 2. Hence adding a leading zero gives the
required equivalence. All pivots equal 2. Each $Q_n$ has order two.
One formal channel suffices.

In fact choose an odd integer $c$ inverse to $r_{n+1}/2$ modulo $2^n$.
Then $2-ct$ vanishes on evaluation modulo $2^n$. Its multiples already
have index $2^n$, so $1/(2-ct)$ works through the entire window.
These rational choices need not persist.

```pycon
>>> from lattice_filtration_equations.stream_synthesis import lacunary_window
>>> windows = [lacunary_window(n) for n in range(1, 8)]
>>> all(compatible(a, b) for a, b in zip(windows, windows[1:]))
True
>>> windows[-1].invariant_factors, windows[-1].pivots
((128,), (2, 2, 2, 2, 2, 2, 2))
>>> [len(w.minimal_taps()) for w in windows]
[1, 1, 1, 1, 1, 1, 1]
>>> local = behavior(StreamBank(((1,),), (2, -3)))
>>> ArithmeticBehavior.from_window((2, -3), windows[2]) == local
True

```

**No finite solution.** If a nonzero integer polynomial $B$ of
degree $d$ passed forever, take $n=(k+1)!$. We would have

```math
2^{(k+1)!}\mid B(r_n),\qquad
|B(r_n)|\le \left(\sum_i|B_i|\right)2^{d(k!+1)}.
```

The bound follows by summing distinct powers of 2 through exponent
$k!$. Eventually the right side is strictly smaller than the divisor.
This forces infinitely many distinct integer roots. Thus no polynomial
witness exists. By §5 no rational bank works. In particular every
coherent finite-width numerical lift has infinite Hankel rank. This
obstruction persists despite constant first pivots, bounded channels,
cyclic quotients and one-block filtrations. A bound on register
dimension without a bound on the rational coefficients gives no
compactness of rational realizations.

The truncations above come from [Menken and Aşan, Example 1](https://www.ejpam.com/ejpam/article/download/1854/297#page=2)
at $p=2$, omitting the term for $k=0$. The finite filters may change
their numerical responses as the horizon grows. In [Tether, §§IV–V](https://people.duke.edu/~hpgavin/SystemID/References/Tether-IEEE-TAC-1970.pdf#page=3)
a partial realization must instead match prescribed numerical Markov
parameters. Only the accepted words must match here.
[DSP V, §4.2](block-inverse.md#42-a-two-port-obstruction-invisible-to-scalar-annihilators)
uses a second factorial series in a two-input example.

No finite prefix can even distinguish this example from a rational
one. More generally **every** finite compatible segment has a rational
extension by DSP II synthesis at its last horizon and leading-zero
restriction. Conversely, ignoring arithmetic may overestimate cost.
Add the integer series with ones at factorial indices and zeros
elsewhere to the gain one half. The numerical column cannot obey an
eventual recurrence, since arbitrarily long zero runs precede further
ones. All tests are still just evenness.

### 7.1. Is any polynomial annihilator enough?

No. In the evaluation construction replace $r_n$ by the even root
modulo $2^n$ of $P(t)=t^2+t+6$. Start at zero modulo 2. Exactly one
of $r_n$ and $r_n+2^n$ lifts, since the derivative is odd. The root
is 2 modulo 4 from length two on. All the previous compatibility,
index and one-register window arguments still apply.

```pycon
>>> def P(x):
...     return x*x + x + 6
>>> def root(n):
...     x = 0
...     for i in range(1, n):
...         x += ((P(x) >> i) % 2) << i
...     return x
>>> all(P(root(n)) % 2**n == 0 and root(n) % 4 == 2 for n in range(2, 33))
True
>>> [6**n // 2**n for n in range(1, 5)]
[3, 9, 27, 81]

```

Now $P$ itself passes at every length. But its discriminant is
$-23$, so it is irreducible over the rationals. Any other accepted
polynomial must be a multiple of $P$. Otherwise an integer polynomial
combination of the two would give a nonzero constant divisible by
every $2^n$. Since $P$ is monic, divisibility holds over the integers.
All accepted polynomial constants are multiples of 6, whereas the
required first pivot is 2. Here the correction for this annihilator
grows as $3^n$. Dropping boundedness in §5(4) would give a false
positive even for this quadratic relation.

## 8. Evolution of the canonical flag

Use ordinary sample energy. By the [tail theorem](delay-filtration.md)
the successive lengths in ascending order are $d_1,\ldots,d_n$,
grouped at equality. Extending the horizon appends just $d_{n+1}$.
A strict gap already present persists under the isometric leading-zero
embedding. The previous whole lattice becomes a proper canonical stage
exactly at a new strict gap. In a tie it is absorbed into the growing
last block. For rational banks only the largest block grows after
stabilization. The minimum covolume at every fixed rank $j\le n$
is permanently $d_1\cdots d_j$. Truncation does not give the reverse
transport in general. Even the whole lattice may project to a proper
subgroup as in §2.

Reversal changes delay to its adjoint. The reversed dual is again
delay stable, with chronological pivots $1/d_1,\ldots,1/d_n$ by
inverse transpose of a triangular basis. Thus one must reverse the
clock as well as dualize. For a weighted diagonal metric with sample
lengths $w_i$, the same triangular-minor proof works if
$`w_i d_{n-i}`$, indexed from zero, is nonincreasing. Already the
ordinary integer plane with sample lengths 1 and 2 has canonical
first axis rather than the delay tail.

**Block version.** With several inputs, equal chronological blocks
are no longer forced by delay closure. The projected successive tail
lattices still have full rank in their blocks. If each is semistable
and their slopes are nonincreasing in time, grouping ties from the
end gives the canonical flag by the ordered quotient criterion.
Under ordinary block delay, each projected lattice is contained in
the next, giving the required covolume ordering at equal block rank.
Semistability was automatic only at rank one. Two independent inputs
with the first tested by one half and the second unrestricted give
$2\mathbb Z\oplus\mathbb Z$ at every tick. Already one tick has a
proper canonical line. With two ticks the canonical plane uses the
second input at **both** times. It is not a time tail. Even independent
coordinate shifts preserve this example. Multiple outputs on one
scalar input retain the original rank-one proof.

The constant profiles in §7 and for $1/2$ agree at all lengths,
although only one family has finite rational state. Even among finite
banks, $1/(2-t^r)$ has this same profile and minimum arithmetic
register count $r$ for each positive $r$. Its denominator is irreducible
by Eisenstein at 2. Retaining the embedded characters and their
transition maps recovers the family by duality. Bare slope data lose
both the time action and its arithmetic consequences.

## 9. State rewrites at every length

Changing the order of rational first-order sections leaves their
zero-state scalar transfer unchanged. There are two separate questions.
Can every history with integral final **output record** run with all
intermediate section records integral? Can the **current state** be
carried through a particular sequence of equation rewrites?

### 9.1. When can the solver stop searching for a section order?

Use the normalized RC factors of [DSP II, §4](filter-equations.md).
For reduced $a_i=p_i/q_i$ between zero and one put
$H_i=q_i-p_it$, $C_i=q_i-p_i$, and multiply the factors to obtain
$H,C$. A proposed prefix with index set $P$ adds the numerator
$`C_P H_{P^c}`$ over $H$. Its observation strengthens no test iff
this numerator lies in $(H,C)$ modulo $t^n$, by §4. Since $H$ is
primitive and $C$ is a nonzero constant, the external correction
stabilizes. Once $t^m\in(H,C)$, **all** prefix decisions freeze
simultaneously. A failing prefix stays failed. Thus either a uniform
order exists or the first impossible horizon is at most $m$. Binary
search using the [fixed-length solver](../src/lattice_filtration_equations/section_order.py)
recovers the first failure. The subset search itself can be exponential.

```pycon
>>> from lattice_filtration_equations.stream_synthesis import first_order_failure
>>> first_order_failure((F(1, 3), F(1, 4), F(1, 6)))
2
>>> first_order_failure((F(1, 2), F(1, 3), F(1, 2))) is None
True

```

### 9.2. A common grid for every rewrite path

Use post-update coordinates and labelled rational poles different
from 0 and 1. Put $o_i=a_i/(1-a_i)$. Form the square matrix $P$
whose row $i$ lists the coefficients, low degree first, of

```math
P_i(z)=\prod_{j\gt i}(1+o_j z).
```

It is invertible by reverse triangularity. An adjacent swap at $i$
changes only row $i$, replacing $u$ by $v+(o_i/o_{i+1})(u-v)$
with $v$ the next row. This is precisely the forced DSP II square.
Consequently every composite of adjacent changes equals
$P_{\mathrm{new}}P_{\mathrm{old}}^{-1}$, with the indices interpreted as
order labels. This proves path independence over the rationals,
including repetitions and the braid relation.

Even among arbitrary maps commuting with each tick and preserving
the last output, there is no other choice. Run $n$ zero-input ticks
in the target order. Two consecutive values of stage $j$ determine
the later value of stage $j-1$ by subtracting the pole times the
earlier value and dividing by $1-a_j$. Repeating recovers the full
state at tick $n$. The zero-input update is lower triangular with
nonzero diagonal, so this recovers the initial state uniquely.

On integer grids keep a partial bijection $(M,L)$ sending $L$ to
$ML$ by $M$, both full sublattices of their respective grids.
Following it by $(N,H)$ gives

```math
(NM,\ L\cap M^{-1}H).
```

These are finite-index spans with inclusion on the left. Associativity
follows by pulling back the three constraints. Inversion reverses the
span. A map followed by its reverse can be the identity on a **proper**
domain. Forgetting the domain loses exactly this guard. [SwapPath](../src/lattice_filtration_equations/stream_swaps.py)
takes the dual of the lattice generated by the rows of all prefix
matrices and the identity. Keeping only the final rows gives the
endpoint test.

```pycon
>>> from sympy import Matrix
>>> from lattice_filtration_equations.stream_swaps import SwapPath, common_domain
>>> from lattice_filtration_equations.filter_equations import sections
>>> poles = F(1, 3), F(1, 2), F(1, 5)
>>> left, right = (SwapPath(poles, w) for w in ((0, 1, 0), (1, 0, 1)))
>>> left.transport == right.transport
True
>>> [abs(Matrix(b).det()) for b in (left.domain, right.domain, left.endpoint)]
[2, 1, 1]
>>> run = sections(poles).run({"x": (15,)})
>>> tuple(int(run[f"s{i}"][0]) for i in range(3))
(10, 5, 4)
>>> common_domain(poles)
((1, 5, 2), (1, 1, 0), (1, 0, 0))

```

The first left swap gives a fractional coordinate $15/2$. Both rational
endpoints are $(12,6,4)$. Thus the obstruction survives restriction
to reachable states after an entirely integral history.

**Largest common domain.** For $0\le k\lt n$ let $g_k$ be the
positive rational gcd of all products of $k$ distinct labelled odds,
including $g_0=1$. The lattice integral along **every** route from
the given order has column basis and index

```math
P\mathrm{diag}(1/g_k),\qquad
\prod_{i\lt j}\mathrm{den}(o_i/o_j).
```

To see this, write the state as $Pw$. Every proper subset can occur
as a suffix in some order. The integer span of all possible rows
equals the span of $`(\prod_{j\in J}o_j)z^{|J|}`$ over proper
subsets $J$, by expansion in one direction and inclusion-exclusion
in the other. The tests on $w$ are precisely $g_kw_k\in\mathbb Z$.
Thus the displayed lattices transport bijectively in all orders.
Updating rational gcds in descending degree after each new pole
takes quadratically many arithmetic steps, with no bound on bit cost.

At each prime write $v_i$ for the valuation of $o_i$. The determinant
of $P$ contributes $\sum_{i\lt j}v_j$. Sorting the valuations shows
that the sum of the valuations of the $g_k$ is
$\sum_{i\lt j}\min(v_i,v_j)$, since each $k$ uses the $k$ smallest.
Subtracting gives the index formula. This is the least restriction of
the initial grid making all routes admissible. It need not be invariant
under execution. Nor need the transport be isometric. For ordinary
Euclidean state metrics a single swap fixes the second row, so
orthogonality forces its first row to be $(1,0)$ by the row sum.
Only equal poles qualify. A transported metric can impose an isometry,
and then the canonical flags transport with it. For distinct fixed
metrics or merely integral transport that conclusion needs a separate
check.

## 10. Changing the clock

A longer record on one clock never adds measurements **between** ticks.
Here are exact reconstruction limits for two small classes. Assume
real continuous-time linear time-invariant dynamics, exact constant
holds, known sampling interval $h\gt0$ and measurements just after
each interval.

For the normalized scalar equation $\dot y=\lambda(x-y)$ with
$\lambda\gt0$, a pole $0\lt a_h\lt1$ determines
$\lambda=-\log(a_h)/h$. The first impulse reading is $1-a_h$.
Several clocks fit exactly when all these rates coincide. If clock
lengths range over all positive reals, positive multiplicative
$a_{h+k}=a_ha_k$ with continuity at zero and nontrivial decay gives
the same assertion by taking logarithms. Rational coefficients at
one clock need not stay rational at refinement. Halving the interval
for pole one half gives $1/\sqrt2$. Conversely a nonzero algebraic
$\lambda h$ gives transcendental $a_h$ by [Hermite–Lindemann](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Transcendental/Lindemann/Basic.html#Complex.transcendental_exp).

For two identical stages in **continuous** cascade, set $a=a_h$ and
$c=\lambda h a$. Solving under one constant input gives the affine
update

```math
\begin{pmatrix}u' \cr v'\end{pmatrix}
=\begin{pmatrix}a&0\cr c&a\end{pmatrix}
\begin{pmatrix}u\cr v\end{pmatrix}
+\begin{pmatrix}1-a\cr 1-a-c\end{pmatrix}x .
```

Indeed $u(s)-x=e^{-\lambda s}(u-x)$, so integrating the second
equation gives $v(s)-x=e^{-\lambda s}(v-x+\lambda s(u-x))$.
The necessary and sufficient test in these coordinates is
$c=-a\log a$ with the displayed input column. Under concatenation
with one held input the off-diagonal coefficient becomes
$a_hc_k+c_ha_k$, hence the law survives every refinement.
The zero-state step response of the second output at tick $j$ is
$1-a^j(1+j\lambda h)$. Even if only that output is measured, the
ratio of successive step errors tends to $a$ and identifies the rate
within this class.

The post-update discrete cascade uses $c=a(1-a)$ instead. The true
coefficient is larger because $-\log a\gt1-a$. At the first tick the
discrete output exceeds the continuous one for unit input. This
distinguishes replacing the internal trajectory by a held end value
from solving the coupled equations. The [DSP II residual](filter-equations.md)
handles the general zero-output cancellation question. Holding an
input for two ticks gives the *same* coarse state as one double
interval. Discarding every other output with independent inputs is
a different operation.

```pycon
>>> from lattice_filtration_equations.filter_equations import feedback
>>> fine = feedback(F(1, 2), F(1, 2))
>>> coarse = feedback(F(1, 4), F(3, 4))
>>> fine.run({"x": (2, 2, -1, -1)})["y"][1::2] == coarse.run({"x": (2, -1)})["y"]
True
>>> fine.run({"x": (0, 2)})["y"][-1] == coarse.run({"x": (2,)})["y"][-1]
False

```

With full state maps for arbitrarily fine clocks, append the held
input as a constant state. If the resulting matrices form a continuous
semigroup with identity at zero and right derivative $G$ there,
the semigroup law gives the differential equation $M'=MG$ and
$M_h=\exp(hG)$. Conversely this exponential has the required
properties. These hypotheses exceed input-output compatibility. At
one clock planar rotations with frequencies differing by $2\pi/h$
give identical sampled autonomous maps and preserve the same quadratic
energy. Two incommensurable clocks remove this frequency ambiguity
in a fixed oriented plane. Hidden modes can still be appended without
changing any external observation. No general identification from
integrality bits or discrete energy identities follows.

## 11. Evidence, limitations and the next equation

| Question | Conclusion and evidence |
| --- | --- |
| H9 | Compatible words give coherent characters and an ideal of streams. Dead ends can disappear from the ideal. Lean verifies the finite pairing and uniform tap argument. |
| H10 | Finite Hankel rank characterizes numerical solutions. For arithmetic solutions it must hold for **some** lift. Section 5 gives an intrinsic polynomial witness instead. |
| H11 | Section 7 proves failure even with one register on every window. The tests check initial instances, not the infinite obstruction. |
| H12 | The joint ideal proves eventual geometric index growth and one growing final block. Lean proves the recurrence with supplied hypotheses. |
| H13 | The clocked character system recovers every finite answer. The DSP II isometric pair and §8 separate weaker summaries. |
| H14 | Partial bijections keep intermediate domains. The common-grid proof is algebraic, checked independently with forced output traces. |
| H15 | Arithmetic width and register minima are jointly attained, even with arbitrarily large numerical savings. The Smith and degree arguments are written proofs. |
| H16 | Scalar and repeated-pole reconstruction require the stated model and sampling assumptions. Rotation aliasing survives every record length. |

For the [earlier hypotheses](filter-equations.md#72-what-remains-of-dsp-i-and-the-eight-hypotheses),
H1 now has a numerical all-length certificate. H3 and H4 acquire an
all-order domain and an unbounded gap in complexity at equal slopes.
H6 has a repeated-pole obstruction. H7 and H8 acquire an exact
uniform inverse, separate circuit costs and a stopping horizon for
order search. H2 and H5 retain their signed reflection and storage
hypotheses. No energy or Schur uniqueness theorem is inferred from
an arithmetic equivalence.

The [reference tests](../tests/test_stream_synthesis.py) compare
the polynomial presentation with numerical congruence kernels, Smith
forms of independently cleared signal matrices and full small residue
boxes. [Circuit tests](../tests/test_stream_equations.py) check
direct polynomial substitution, restarts, bounded reconstruction and
Hankel ranks. [State tests](../tests/test_stream_swaps.py) reconstruct
transports independently from zero-input histories. Exact integer
and rational operations can still require large matrices and large
coefficients. The [formal results](../lean/README.md#dsp-iii--one-category-equation-for-every-record-length)
concern mathematical models. They do not prove the Python implementation,
the complete classification or the analytic claims.

**DSP IV priority.** For a specified reachable lattice and two orders,
decide whether some route carries the entire lattice integrally.
The common grid answers the universal quantifier. Existence of a
route asks for connectivity among admissible orders, with different
objectives for index loss and the number of swaps. Then study two-input
matrix denominators, where the principal generator and rank-one tail
arguments need replacement. See the [continuation](continuation-prompt.md#parallel-direction--sampled-systems-and-digital-filters)
and [literature assessment](stream-equation-neighbors.md).
