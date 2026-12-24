# DSP II — Digital lattice filters as category equations

[Sampled systems](examples/sampled-systems.md) · [DSP I](sampled-filter.md) · [Inverse problem](delay-filtration.md) · [Sources and comparison](filter-equation-neighbors.md) · [Lean scope](../lean/README.md#dsp-ii--filter-equations)

Send 3 through two sections, initially at rest. Each moves partway from
its old reading to the new input. The first retains half its old value,
the second a third. Exchange them.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.filter_equations import (
...     C, I, O, Circuit, Gate, boundary, evaluated, factor_join, feedback,
...     unfolded, cascade, sections, swap_scale, swap, held_pair)
>>> a, b = F(1, 2), F(1, 3)
>>> ab, ba = cascade(a, b), cascade(b, a, ("B", "A"))
>>> for circuit in (ab, ba):
...     print(circuit.observe(1, ("u", "v")).apply((3,)))
(Fraction(3, 2), Fraction(1, 1))
(Fraction(2, 1), Fraction(1, 1))

```

Both outputs are 1. Only one implementation keeps both states integral.
**Which equation did we solve, and what did the exchange preserve?**

1. [Wiring](#1-what-does-an-equation-say) specifies dependencies.
2. [Feedback](#2-solving-a-feedback-equation) turns those dependencies into a unique signal solution.
3. [Swaps](#3-when-can-two-implementations-be-exchanged) require a commuting state diagram.
4. [Arithmetic](#4-which-lattice-does-an-equation-generate) distinguishes implementations and lets us design them.
5. [Reflection stages](#5-can-we-recover-the-equation-from-a-filter) recover a factorization from coefficients.
6. [Sampling](#6-does-discretization-respect-composition) can change composition.
7. [Conclusions](#7-what-has-been-established) separate the evidence for H1–H8.

## 1. What does an equation say?

### 1.1. Connection algebra and a separate interpretation

Use [the pinned implementation](https://github.com/kummahiih/python-category-equations/tree/77fe468c8b05159eb74de25540d649afc9f26395)
with one connector. For ordinary strings `C(x)` exposes the same
label on the left (`.sinks`) and right (`.sources`). Each `*` joins
**every** exposed right label to **every** exposed left label of the
next term. It retains the outer interfaces and both sets of frozen
operations. `+` unions operations and interfaces. `-` discards
operations and interface members separately. `evaluate()` invokes
the connector once per retained operation. Its order is irrelevant
to edge collection. It is not a schedule for evaluating a recurrence.

Literal `I` passes and `O` terminates under special dispatch.
The [comparison](filter-equation-neighbors.md) shows failures of
unrestricted associativity and substitution. With ordinary labels
use the edge-free term `C(*left)*O + O*C(*right)` to describe a
boundary. `boundary` subtracts the old boundary and adds the requested
one. It hides ports from later products and leaves every edge in place.

Now decorate the vertices. At a tick each name holds one rational
value. Over time it denotes a signal. A wire copies, a gain multiplies
a single predecessor, a sum adds its distinct predecessors once each,
and a delay reports its stored value. Every outgoing edge sees the
same value. Inputs are supplied externally. Output order is specified
separately because an exposed set forgets permutations. The
[interpreter](../src/lattice_filtration_equations/filter_equations.py)
compiles the edges received by the actual callback, checks ports and
arities, and topologically sorts after cutting the **inputs to delays**.
All registers commit together after the tick.

### 1.2. The smallest terms

In this table `x,y,z` and the other short names are distinct string
labels. Arrows list **all** evaluated edges, with consecutive arrows
denoting consecutive edges. Interfaces list left then right.
The input and output fragments are open port declarations. A free
output still needs a driver before execution.

| Component | Upstream expression | Exposures | Edges | Typed action and integer grid |
| --- | --- | --- | --- | --- |
| Input | `C(x)*O` | x / none | none | prescribe a word, grid $`\mathbb Z^N`$ |
| Output | `O*C(y)` | none / y | none | read the named word, projection may lose information |
| Through wire | `C(x)*C(y)` | x / y | x→y | identity on words |
| Gain at g | `C(x)*C(g)` | x / g | x→g | $g=(p/q)x$ in lowest terms, integral on $`q\mathbb Z^N`$ |
| Sum at s | `C(x,z)*C(s)` | x,z / s | x→s, z→s | $(x,z)\mapsto x+z$, kernel $(r,-r)$ |
| Copy into wires | `C(x)*C(y,z)` | x / y,z | x→y, x→z | $x\mapsto(x,x)$, diagonal lattice, Gram $2I$ |
| Unit delay at d | `C(x)*C(d)` | x / d | x→d | $Dx$, zero first sample, kernel last axis |
| Closed loop | `C(y)*C(d)*C(f)*C(y)` | y / y | y→d→f→y | delayed gain with equality at y, zero seed forces zero |
| First order | `feedback(a,b).term` | x / y | x→drive→y, y→delay→loop→y | $y=aDy+bx$, integral domain in section 4 |
| Accumulator | `feedback(1).term` | x / y | same five edges | prefix sums, unimodular with first-difference inverse |
| Reflection | `synthesis_equation((k,)).term` | f1,d1 / g1,g0 | f1→f0→g0, d1→a1→f0→b1→g1, d1→g1 | signed two-port equations in section 5, reduced denominator $q$ gives index $`q^2`$ |

All record statements here use zero prehistory. For a closed autonomous
loop read y as a wire, with an input from f. `Circuit`
requires at least one external input. The next calculation shows why
duplicating an edge never doubles a value. To subtract a signal, attach
a gain of $-1$ before a sum.

```pycon
>>> x, y, z = "x", "y", "z"
>>> C(x, x) == C(x), evaluated(C(x)*C(y) + C(x)*C(y)) == {(x, y)}
(True, True)
>>> diff = C(x)*C(y) + C(z)*C("neg")*C(y)
>>> sub = Circuit((x, z), (y,), {"neg": Gate("gain", -1), y: Gate("sum")}, diff)
>>> sub.run({x: (2, 4), z: (3, 1)})[y]
(Fraction(-1, 1), Fraction(3, 1))
>>> deleted = diff - C(x)*C(y)
>>> sorted(evaluated(deleted)), sorted(deleted.sources)
([('neg', 'y'), ('z', 'neg')], [])

```

A useful fragment of composition is now precise. With disjoint internal
names, one right output and one left wire input, the product makes
exactly that connection. Each pair of solutions agreeing at the wire
glues uniquely. More ports require labelled pairings, formed as a
union of individual edges followed by boundary repair. The
[relational proof](filter-equation-neighbors.md#1-making-connections-matching-wires-and-eliminating-variables)
also covers nonfunctional systems. Numeric gain products arise by
eliminating intermediate values. No equality between scalar multiplication
and upstream `*` is assumed.

## 2. Solving a feedback equation

### 2.1. One graph rewrite and one signal elimination

Construct a feedback term in two ways. The actual upstream
`get_route` search factors the join. `factor_join` checks the final
**tree** and verifies [contextual equality](equality-saturation.md)
at each step. A budget exhausted before the target raises an error.

```pycon
>>> from lattice_filtration_equations import context_equal
>>> path = factor_join()
>>> print(path[0])
C(loop) * C(y) + C(drive) * C(y)
>>> path[-1] == C("loop","drive")*C(y), all(context_equal(t, path[0]) for t in path)
(True, True)
>>> raw = C(x)*C("drive") + C(y)*C("delay")*C("loop") + path[-1]
>>> rec = feedback(a, 1-a)
>>> sorted(rec.edges)
[('delay', 'loop'), ('drive', 'y'), ('loop', 'y'), ('x', 'drive'), ('y', 'delay')]
>>> evaluated(raw) == rec.edges, context_equal(raw, rec.term)
(True, False)
>>> context_equal(boundary(raw, (x,), (y,)), rec.term)
True

```

[FilterWiring.lean](../lean/LatticeFiltration/FilterWiring.lean)
proves the factorization, exposed ports and edge predicate in the
local `GraphAlgebra` model. For these five named vertices it sums
incoming rational signals and imposes the gate laws. Write $d,f,g$
for `delay, loop, drive`. The signal equations are

```math
d=Dy,\qquad f=ad,\qquad g=bx,\qquad y=g+f .
```

Substitution gives $y=bx+aDy$. Conversely that equation restores
all internal signals by the first three laws, uniquely.
`eliminate` proves both implications and `solve` identifies the
external solution. A different decoration of the **same term** can
change it, even changing feedback into accumulation.

### 2.2. Why a cycle is safe here

Number samples starting at 1. The prehistory value $`y_0=s`$ makes
the external drive $`w=bx+as e_1`$ on a finite record, with $D$
still zero-filled. On streams call $F$ guarded if agreement of two
arguments on the first $j$ samples gives agreement of their images
on the first $j+1$. The map $F(y)=w+aDy$ is guarded for every $a$.
After $j$ substitutions the first $j$ entries are independent of
the seed. The diagonal taking sample $j$ after $j$ substitutions
is a fixed point by this same agreement. Any fixed point agrees on
every prefix, proving uniqueness. Causality follows by induction
on time. This uses no convergence or stability bound.

More generally, with total deterministic gates a delay on each
cycle gives a unique run for prescribed register values, by the
topological schedule in section 1. A direct feedback $y=y+x$ can have
no solution or many. Even $y=2y+x$ has a unique solution, but the
scheduler deliberately rejects that instantaneous cycle.

### 2.3. A finite solution is another equation

Since $`D^N=0`$ on $N$ ticks, multiplication on either side telescopes.

```math
(I-aD)^{-1}=\sum_{j=0}^{N-1}a^jD^j,\qquad
y_i=a^i s+b\sum_{j=1}^i a^{i-j}x_j .
```

Here $I$ is the identity linear map. A tapped delay line expresses
the polynomial with distinct tap vertices, each term of the form
`C(delayed)*C(tap)*C(y)`. Gains are $`ba^j`$. The zero-state FIR
and recursive equations have different internal signals, graphs and
contexts. Their **external typed maps on this horizon** coincide.
A unit impulse at tick one separates them at tick $N+1$ if $`ba^N\ne0`$.

```pycon
>>> fir = unfolded(a, 1-a, 3)
>>> context_equal(fir.term, rec.term), fir.observe(3) == rec.observe(3)
(False, True)
>>> fir.observe(4) == rec.observe(4)
False
>>> rec.run({x: (2, 0, 0)}, {"delay": 2})[y]
(Fraction(2, 1), Fraction(1, 1), Fraction(1, 2))

```

This is a **typed** substitution rule with a horizon and initialization
guard. The graph search cannot justify it on its own. Replacing the FIR
by a feedback section inside a system also requires that the new
connections remain well posed. Conversely every rational causal
lower triangular Toeplitz map on a fixed scalar record has such an
FIR term. Its first column determines all taps, giving a faithful
coefficient description once the order and zero padding are fixed.
There is no faithful encoding of arbitrary implementations by external
maps. For example, two consecutive minus signs cancel.

The same recipe realizes any scalar recurrence with finitely many
rational delayed inputs and delayed outputs after dividing by a
nonzero current-output coefficient. Share the delay chains, give
each summand a distinct gain label, then join them. Conversely
cutting the delays in any accepted circuit gives a linear update and
readout. Any rational state update and readout can be wired back by
one register per state coordinate and one gain per matrix entry,
using explicit zero gains for zero rows. The round trip preserves
the chosen tick semantics and permits redundant or renamed vertices.

## 3. When can two implementations be exchanged?

### 3.1. The output forgets the order

From here $a,b$ are **two poles**, with gains $1-a,1-b$.
The second reads the newly updated first state. Write the one-tick
machine with input first and emitted signal last.

```math
\delta_{ab}(x,(u,v))=((u',v'),v'),\qquad
u'=au+(1-a)x,\qquad v'=bv+(1-b)u'.
```

The actual term is the product of two repaired sections. Their only
new edge goes from `u` to the second input wire `link1`. The left
and right exposures are `x` and `v`. Keep the labels `A` and `B`
on the physical blocks to see the changed connections. If labels
instead refer to slots, the gate table alone changes.

```pycon
>>> ab.term == ba.term, context_equal(ab.term, ba.term)
(False, False)
>>> context_equal(ab.term, cascade(b, a).term)
True
>>> for origin, target in sorted(ab.edges - ba.edges):
...     print(origin, "->", target)
A.drive -> u
A.loop -> u
B.drive -> v
B.loop -> v
link1 -> B.drive
u -> A.delay
v -> B.delay
x -> A.drive
>>> ab.observe(3) == ba.observe(3)
True
>>> ab.observe(3, ("u", "v")) == ba.observe(3, ("u", "v"))
False

```

On zero-start records and as causal formal series, elimination gives

```math
(1-(a+b)D+abD^2)v=(1-a)(1-b)x,\qquad
H_{ab}(t)=\frac{(1-a)(1-b)}{(1-at)(1-bt)}=H_{ba}(t).
```

Write $`t=z^{-1}`$ for formal delay. This proof includes repeated
poles and uses no division by $a-b$. It also solves a restricted
inverse problem. Given an impulse response **known** to have this
form with nonzero first coefficient $`h_0`$, the first two coefficients
give $`a+b=h_1/h_0`$ and $`ab=h_0+a+b-1`$. Factor the resulting quadratic
and check the domain. For an unknown longer response the recurrence
must also be checked. Two observations cannot establish the model.

For arbitrary initial states $(u,v)$ and $(w,z)$ one gets the same
future outputs for **all** inputs precisely when

```math
bv+a(1-b)u=az+b(1-a)w,\qquad ab(v-z)=0.
```

Two ticks on input zero force these conditions. Conversely both
first outputs then agree for any first input. The second-order
recurrence propagates agreement from tick two onwards, since the
only possible discrepancy from tick zero has coefficient $ab$.
Lean checks this as a relation closed under stepping (`observable_iff`).

Section order also matters in finite-precision design.
[Liu and Peled (1975), p. 464](https://doi.org/10.1109/TASSP.1975.1162714)
optimize pole-zero pairing and section order to reduce roundoff under
dynamic range constraints. Here arithmetic is exact. The question is
which initial state to use after swapping two sections, and whether
that state has integer coordinates.

### 3.2. The state map is forced

We want a single map $S$ that makes the following square commute on
**all** rational states and inputs. Denote state spaces by $U,V$.

```math
\begin{array}{ccc}
X\oplus U & \xrightarrow{\delta_{ab}} & U\oplus Y \cr
\downarrow{\scriptstyle \mathrm{id}_X\oplus S} && \downarrow{\scriptstyle S\oplus\mathrm{id}_Y}\cr
X\oplus V & \xrightarrow{\delta_{ba}} & V\oplus Y
\end{array}
```

The sum symbol here denotes a product of coordinate spaces.
The required equality of typed composites is

```math
(S\oplus\mathrm{id}_Y)\circ\delta_{ab}
=\delta_{ba}\circ(\mathrm{id}_X\oplus S).
```

To test this equality put

```math
S_t(u,v)=(v+t(u-v),v),\qquad
d=a(1-b)-tb(1-a).
```

The top route minus the bottom route has state discrepancy
$(d(u-x),d(u-v))$ and output discrepancy $d(u-v)$. Thus $`S_t`$
works exactly when $d=0$. Induction composes commuting squares and
transports final states and output words (`Commutes.comp`, `Commutes.word`).

**Uniqueness without assuming linearity.** Suppose $b(1-a)\ne0$.
Every $(u,v)$ is reached in one step from $(u,(v-(1-b)u)/b)$ on
input $u$. Both machines emit their new second coordinate. Hence the
square forces $`S(u,v)_2=v`$ everywhere. Comparing the outputs on
input zero forces

```math
t=\frac{a(1-b)}{b(1-a)},\qquad S=S_t.
```

This proves uniqueness even among arbitrary functions. It is
invertible exactly when $a(1-b)\ne0$, since
$`S_r S_t=S_{rt}`$. At exceptional parameters a commuting map exists
**if and only if** the scalar equation $d=0$ has a solution. Indeed,
for $b\ne0$ the same reachability argument forces the output
identity even when $a=1$. For $b=0$ the old state $(a-1,0)$ with
input $a$ reaches the same new state as zero with zero input. The
reverse first section writes the input, forcing $a=0$. At $(0,0)$
or $(1,1)$ the identity works. Thus zero-start output equality can
hold even when no such map exists, for example $a=1/2,b=0$.

```pycon
>>> t = swap_scale(a, b)
>>> t, swap(t, F(3, 2), 1)
(Fraction(2, 1), (Fraction(2, 1), Fraction(1, 1)))
>>> ab.run({x: (0,)}, {"A.delay": 1})["v"], ba.run({x: (0,)}, {"B.delay": 1})["v"]
((Fraction(1, 3),), (Fraction(1, 6),))

```

### 3.3. What the determinant obstructs

In the integer chart $(u-v,v)$ the map is diagonal with entries
$t,1$. For $t=m/n$ reduced with $n\gt0$ the largest grid domain
has $n\mid u-v$, index $n$. Its image has $m\mid w-z$, index
$\lvert m\rvert$ for $m\ne0$, and rank one otherwise. These sharp
divisibilities are `grid_domain` and `grid_range`. Consequently the
map is integral exactly for integer $t$, unimodular exactly for
$t=\pm1$, and orthogonal in the **original** standard coordinates
exactly for $t=1$ by the column norms. With positive RC poles,
unimodularity already forces equal poles.

For the opening example, $S(u,v)=(2u-v,v)$ is the unique rational
intertwiner. It misses precisely the integer pairs with odd difference.
Its determinant 2 obstructs an isomorphism of the two designated grids
compatible with the machines. The abstract grids are both $`\mathbb Z^2`$.
Neither is assumed invariant under an update. In fact a nonintegral
rational eigenvalue rules out an autonomous invariant full lattice.
See the [genuinely integral comparison](filter-equation-neighbors.md#3-what-an-integer-realization-demands).

For chosen Gram matrices the exact isometry test is
$`S^{\mathsf T}G_{ba}S=G_{ab}`$ together with a bijection of the
specified lattices. It transports every canonical stage. A positive
common metric factor is sufficient too, since all slopes shift by the
same amount. For a lattice isomorphism the weaker exact test for
flag preservation is equality of stage ranks and transport of the
corresponding real spans, by saturation. In rank two it suffices to
test whether the canonical lines correspond, including absence on
both sides. On the standard grids the flags each have only one jump,
so either unimodular case works. Even the identity fails if one metric
has a canonical line and the other is semistable.

### 3.4. Do the two routes through three swaps agree?

Three adjacent interchanges reverse a triple. Let $`L_t`$ act by $`S_t`$
on the first pair of states and $`R_t`$ on the last pair, keeping the
other coordinate fixed. Each is a state rewrite for its adjacent
sections since the second output of that pair is unchanged. For poles
$a,b,c$ strictly between zero and one, set $o(a)=a/(1-a)$,
$t=o(a)/o(b)$ and $r=o(b)/o(c)$. The middle interchange has parameter
$tr=o(a)/o(c)$ on either route. With the rightmost map applied first,

```math
L_r R_{tr} L_t = R_t L_{tr} R_r.
```

Indeed both send $(u,v,w)$ to

```math
\big(tru+(1-tr)(rv+(1-r)w),\ w+tr(v-w),\ w\big).
```

**Intermediate guards break the braid law.** Take poles
$(1/3,1/2,1/5)$, so $t=1/2$ and $r=4$. Require all three coordinates
to be integral after **each** interchange. The right route works on
every integer triple. Its first step multiplies $v-w$ by four and
its second leaves this new difference unchanged, so the final halving
is safe. The left route works exactly when $u-v$ is even. For example
$(1,0,0)$ goes through $(1/2,0,0)$ on the left but both total maps
give $(2,0,0)$. This tests state coordinates during a rewrite, a
different condition from integrality during signal execution.
Lean proves `braid` and the two exact domains in `braid_guards`.

## 4. Which lattice does an equation generate?

### 4.1. Make the observation explicit

For zero start, `observe(N, names)` drives each input basis impulse
through the evaluated graph. It returns an existing
[weighted kernel](weighted-kernels.md) with unit masses and time first.
Let $T$ be its rational matrix on $k$ input coordinates.

| Choice | Construction | Information |
| --- | --- | --- |
| Output history | $`T\mathbb Z^k`$ | attainable signals |
| Updated state histories | stack all updated registers instead | implementation and timing |
| Last updated state | retain only the last state rows | fixed-horizon reachable group |
| Exact kernel | $`\mathbb Z^k\cap\ker T`$ | indistinguishable differences |
| Integral source | $`K(T)=\lbrace x\in\mathbb Z^k:Tx\in\mathbb Z^m\rbrace`$ | congruences after clearing denominators |
| Metric | $`B^{\mathsf T}GB`$ in a column basis $B$ | lengths, covolumes and canonical filtration |

A fixed rational image lies in a scaled grid and is a lattice in its
span. With dependent columns use an actual image basis before taking
a Gram matrix. At unbounded horizons even one pole $1/2$ reaches
every dyadic rational from integer words, a nondiscrete group.
Forgetting a state at a fixed horizon is also consequential. The
quotient by the exact kernel is the image as a group. The quotient
by $K(T)$ is the finite image of $Tx$ modulo one. If fewer rows give
$`T_0`$, the extra information discarded modulo one is precisely
$`K(T_0)/K(T)`$ by the map between these finite quotients.

```pycon
>>> from lattice_filtration_equations.delay_filtration import (
...     DelayLattice, cascade_indices, uniform_order)
>>> endpoint = ab.observe(2, final=True)
>>> from lattice_filtration_equations.saturated_agreement import integral_kernel
>>> null = integral_kernel(endpoint.cleared().numerator, 2)
>>> null.rank, null.verify(), endpoint.apply((6, -5))
(1, True, (Fraction(0, 1),))
>>> repeated = cascade(a, a)
>>> repeated.run({x: (1, -1)})["v"]
(Fraction(1, 4), Fraction(0, 1))
>>> repeated.observe(2, final=True).integral_source().index
4
>>> DelayLattice(repeated.observe(2).integral_source().level.kernel).invariant_factors
(4, 4)

```

Here the last scalar test misses a factor four. In contrast, the
**last vector** of all updated section states detects the whole
integral history for any finite cascade of fixed reduced RC sections.
Apply [DSP I's endpoint theorem](sampled-filter.md#3-which-integer-words-give-integer-readings)
to the first section, then its now integral history to the next,
and continue. `cascade_terminal_iff` checks two, including repeated
poles. A changing clock or a different observation can break this.

For a commutative square $T'P=QT$, a map $P$ of input grids and
$Q$ of observation grids carry images, exact kernels and integral
sources forward. They induce the corresponding quotient maps.
Reflection of the two kernel conditions requires respectively that
$Q$ kill no nonzero attainable value and that $Qy$ integral imply
$y$ integral on **attainable** values. With bijective input change
these are necessary and sufficient for exact transport. In particular
the state swap identifies the rational reachable groups generated by
the same integer inputs when invertible. It need not reflect
integrality. A metric is extra data even after this test.

### 4.2. The arithmetic cost of an exchange

Let $a=p/q$, $b=r/s$ be reduced in $(0,1)$, $c=q-p$, $d=s-r$,
$`H_a=qI-pD`$ and $`H_b=sI-rD`$. Put $`K_0=H_aH_b\mathbb Z^N`$.
Let $`K_{ab},K_{ba}`$ test both state histories and $`K_v`$ the common
whole output only. Define

```math
A_N=\gcd(c,s^N),\qquad B_N=\gcd(d,q^N),\qquad J_N=(qs)^N.
```

**Index and correction theorem.** Relative to the full input grid,

```math
[\mathbb Z^N:K_{ab}]=J_N/A_N,\quad
[\mathbb Z^N:K_{ba}]=J_N/B_N,\quad
[\mathbb Z^N:K_v]=J_N/(A_N B_N).
```

Indeed $`x=H_a w`$ with integral $w$ is necessary and sufficient for
the first history to be integral, in which case it equals $cw$.
Thus $`K_{ab}/K_0`$ identifies with the kernel of multiplication by
$c$ in $`\mathbb Z^N/H_b\mathbb Z^N`$. DSP I identifies the latter
group as cyclic of order $`s^N`$. This gives the first correction,
and reversing gives the second. They are coprime since $c$ is
coprime to $q$. Hence the intersection is $`K_0`$ and their sum
modulo $`K_0`$ is cyclic of order $`A_N B_N`$.

The sum is exactly $`K_v`$. For $`x\in K_v`$, the equation $`H_b v=d u`$
implies $`dx\in K_{ab}`$, and $`q^Nx\in K_{ab}`$ by clearing the first
history. Thus $`B_Nx\in K_{ab}`$. Symmetrically $`A_Nx\in K_{ba}`$.
Bézout proves the claim. In particular the loss $`K_v/K_{ab}`$ is
cyclic of order $`B_N`$. This is an observation-dependent obstruction.
The determinant of $S$ alone does not compute it. For instance poles
$1/2,2/3$ give $t=1/2$ but neither order loses any words.

### 4.3. Reading the canonical filtration from indices

Each full-history domain is delay stable. On a zero-prefixed word
$(0,x)$ membership is exactly membership of $x$ one horizon shorter.
Let $`I_j`$ be the index at length $j$, with $`I_0=1`$. The last $j$
coordinates support a saturated tail of rank $j$ and covolume $`I_j`$.
Its quotient by the shorter tail therefore has length $`I_j/I_{j-1}`$.
These lengths are nondecreasing. Keep the **ends of runs of equal
lengths** to obtain the canonical filtration. The
[tail theorem and its proof](delay-filtration.md#1-why-the-clock-orders-the-filtration)
give all rank minima for any single-clock delay-stable full lattice.

```pycon
>>> cascade_indices(a, b, 2)
(36, 18, 18)
>>> for system in (ab, ba):
...     K = system.observe(2, ("u", "v")).integral_source()
...     L = DelayLattice(K.level.kernel)
...     print(K.verify(), K.level.kernel, L.pivots, L.invariant_factors)
...     print([stage.rank for stage in L.stages])
True ((36, 6), (0, 1)) (6, 6) (36,)
[0, 2]
True ((18, 6), (0, 1)) (6, 3) (18,)
[0, 1, 2]

```

For the opening poles, $`A_N=1`$ and $`B_N=2`$ for every $N\ge1$.
At **every** $N\ge2$ the first order is semistable and the reverse
order has a canonical line generated by the last impulse times 3.
All remaining slopes there are $\log 6$. This is a geometric
obstruction even up to similarity of these input lattices.
At two ticks the respective Gram matrices in the printed bases are

```math
\begin{pmatrix}1296&216\cr216&37\end{pmatrix},
\qquad
\begin{pmatrix}324&108\cr108&37\end{pmatrix}.
```

The reverse translation is constructive. The
[minimum-channel theorem](delay-filtration.md#3-how-many-outputs-are-necessary)
builds a rational FIR category equation for **every** delay-stable
finite-index input lattice. Two isometric lattices can require
different numbers of channels. This distinguishes the full action
of delay from the filtration that it induces.

### 4.4. What do all factorizations recover together?

Take any nonempty finite family of sections with reduced poles
$`p_i/q_i`$ strictly between zero and one. Use zero initial states
and integer words of length $N\ge 1$. Write

```math
H_i=q_i I-p_iD,\qquad c_i=q_i-p_i,\qquad
H=\prod_i H_i,\qquad C=\prod_i c_i.
```

Use subscripts on $C,H$ for products over a subset of sections.
Here $C$ is an integer. Each section acts by $`c_i H_i^{-1}`$. These maps commute. Let
$`K_\sigma`$ require integral histories at **every section output**
in order $\sigma$, and $`K_v`$ require only an integral **whole external
record**. Then

```math
\bigcap_\sigma K_\sigma=K_0=H\mathbb Z^N,\qquad
\sum_\sigma K_\sigma=K_v
=\lbrace x\in\mathbb Z^N : Cx\in K_0\rbrace .
```

The sum permits addition of words accepted in different orders.
A given word need not pass in any one order.

**Proof.** Each prefix cancels factors of $H$ on $`K_0`$, and each
order ends at $`CH^{-1}x`$. This gives one inclusion in each formula. To reverse
them, fix a prime $\ell$ dividing $`Q=\prod_i q_i`$. Call a rational
number integral at $\ell$ if its reduced denominator avoids $\ell$.
Split the sections into two classes.

- If $`\ell\mid q_i`$`, the **inverse** `$`H_i/c_i`$ preserves integrality
  at $\ell$ since $`\ell\nmid c_i`$.
- Otherwise $`H_i^{-1}`$ and the **forward** map preserve it, since
  $`\det H_i=q_i^N`$.

Put the first class first. If $x$ passes every order, the output of
this first block is integral. Divide by the block's product of gains
$`c_i`$ and apply the remaining $`H_i^{-1}`$. Thus $`H^{-1}x`$ is integral
at $\ell$. This holds at every possible denominator prime, proving
the intersection claim.

Conversely, for $`x\in K_v`$ choose order $`\sigma_\ell`$ with the
first class **last**. Work forward from $x$ through the second class
and backward from the integral output through the first. All prefix
values are integral at $\ell$. Their denominators divide $`Q^N`$, so

```math
m_\ell x\in K_{\sigma_\ell},\qquad
m_\ell=\left(Q/\ell^{v_\ell(Q)}\right)^N.
```

The integers $`m_\ell`$ have gcd one. A Bézout combination gives the
desired sum, using at most one order per denominator prime.

### 4.5. Can a single order recover the external domain?

**Uniform order criterion.** A fixed order has $`K_\sigma=K_v`$ for
**every** horizon exactly when

```math
\gcd(q_i,c_j)=1\quad\text{whenever }i\text{ precedes }j.
```

Thus put a precedence edge $j\to i$ for each nontrivial gcd.
A topological ordering solves the factorization problem. A directed
cycle rules out a uniform solution among these permutations.

**Sufficiency.** At each prime, before the first $`q_i`$ divisible by
$\ell$ one can work forward. From that section onward all $`c_j`$ are
units at $\ell$, so one can work backward from the output. If no
$`q_i`$ is divisible, work forward throughout.

**Necessity by a finite witness.** Suppose $i$ precedes $j$ and
$\ell$ divides both $`q_i`$ and $`c_j`$. Put $`e=v_\ell(C)`$ and
$`m=\ell^e`$. Take the set $E$ consisting of $i$ and every section
after it whose denominator is divisible by $\ell$. Choose horizon
$N=e\lvert E\rvert$. Encode a word by its coefficients in increasing
powers of $z$, with delay multiplication by $z$ modulo $`z^N`$.

Work first modulo $m$. For each $k\in E$, $`p_k`$ is a unit. The
finite geometric identity gives

```math
f_k=-p_k^{-1}\sum_{h=0}^{e-1}(q_k/p_k)^h z^{e-1-h},
\qquad (q_k-p_kz)f_k=z^e,
```

since $`q_k^e=0`$ modulo $m$. Lift $`\prod_{k\in E} f_k`$ to an integer
word $w$ of length $N$. Then $Hw=0$ modulo $m$ because the factors
in $E$ supply $`z^N`$. Hence $x=Hw/m$ is integral and its output
$Cw/m$ is integral.

Yet the record just after $i$ is $`C_P H_S w/m`$, where $P$ is the
prefix ending at $i$ and $S$ the remaining suffix. Modulo $\ell$,
$`H_S w`$ has a nonzero coefficient at $`z^{N-1}`$. Indeed each
$k\in E$ after $i$ supplies $`z^e`$, the remaining $`f_i`$ contributes
$`-p_i^{-1}z^{e-1}`$, and the other suffix factors have unit constant
terms. Since $`\ell\mid c_j`$ in the suffix, $`v_\ell(C_P)\lt e`$.
The last reading of that prefix is fractional.

For example, poles $1/3$ and $1/4$ force opposite precedence edges.
At one tick the two orders accept $6\mathbb Z$ and $4\mathbb Z$.
Their intersection is $12\mathbb Z$ and their sum $2\mathbb Z$.
Input 2 passes the external test but fails both implementations.
These two theorems are written arguments for the stated normalized
sections with exact arithmetic.

```pycon
>>> t1, t2 = F(1, 3), F(1, 4)
>>> uniform_order((t1, t2)) is None, uniform_order((a, b))
(True, (1, 0))
>>> sections((b, a)).run({"x": (3,)})["s1"]
(Fraction(1, 1),)

```

### 4.6. Synthesis for a prescribed record length

At fixed $N$, a cycle can be harmless. Test a subset $P$ of section
indices as a proposed prefix, with complement $S$. Let $`e_1`$ denote
the first sample impulse. The prefix output is integral on every
word of $`K_v`$ **if and only if**

```math
C_P H_S e_1\in H\mathbb Z^N+C\mathbb Z^N.
```

Indeed $`K_v`$ is the intersection of the integer grid and
$`(H/C)\mathbb Z^N`$. Its dual is the sum of their duals,

```math
K_v^{\ast}=\mathbb Z^N+C H^{-\mathsf T}\mathbb Z^N.
```

This follows by dualizing the sum on the right and using biduality
for full rational lattices. Each row of $`C_P H_P^{-1}`$ must lie
in this dual. Transpose the rows, multiply by $`H^{\mathsf T}`$ and
reverse time to replace the transposed delay by $D$. This gives the
displayed membership test on **all columns**. Only the first is needed
since the others are its delays and the target is closed under delay.

An order works exactly when it adds one index at a time through
passing subsets from empty to full. The
[solver](../src/lattice_filtration_equations/section_order.py)
computes one Hermite basis for the target, then searches these chains
in lexicographic order, testing each subset at most once.
[Independent tests](../tests/test_section_order.py) compare all
permutations of small circuits by their exact admissibility indices.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.section_order import horizon_order
>>> poles = (F(1, 3), F(1, 4), F(1, 6))
>>> horizon_order(poles, 1), horizon_order(poles, 2)
((0, 1, 2), None)

```

At one tick $12\to8\to6\to5$, and the external gain $5/12$ forces
the input to be a multiple of 12. At two ticks no order works. Even
when a better order exists, the selected one can change. For poles
$(1/2,1/3,1/2)$ the original order passes at one tick. At two ticks
input $(6,-8)$ gives first record $(3,-5/2)$ and final record $(1,0)$.
Putting the section with pole $1/3$ first restores full admissibility.

## 5. Can we recover the equation from a filter?

### 5.1. Two orientations of the same local relation

Use real reflection coefficients in **increasing** stage order, exact
rationals in [Python](../src/lattice_filtration_equations/reflection_equations.py).
Follow the equations in Arm's [FIR](https://arm-software.github.io/CMSIS-DSP/main/group__FIR__Lattice.html)
and [IIR](https://arm-software.github.io/CMSIS-DSP/main/group__IIR__Lattice.html)
references, independently of array layout or machine rounding. For
stage $m$ let $`d_m=Dg_{m-1}`$, the previous backward sample. Analysis
starts with $`f_0=g_0=x`$ and ascends from 1 to $M$.

```math
f_m=f_{m-1}+k_m d_m,\qquad g_m=d_m+k_m f_{m-1}.
```

Synthesis drives $`f_M`$, descends to 1, and sets $`g_0=f_0`$.

```math
f_{m-1}=f_m-k_m d_m,\qquad g_m=d_m+k_m f_{m-1}.
```

Here are the actual local terms before boundary repair. Use distinct
labels at each stage. Write `f,d,u,g` for the names of the ports
$`f_{m-1},d_m,f_m,g_m`$. The gain at `b` is $k_m$ in both terms.
The gain at `a` is $`k_m`$ for analysis and $`-k_m`$ for synthesis.

```python
analysis = C(f)*(C(u) + C(b)*C(g)) + C(d)*(C(g) + C(a)*C(u))
synthesis = (C(u) + C(d)*C(a))*C(f)*C(b)*C(g) + C(d)*C(g)
```

Each path contributes its consecutive directed edges. For instance
synthesis gives `u→f`, `d→a→f`, `f→b→g` and `d→g`, exposing inputs
`u,d` and outputs `g,f` after repair. Add the delay edge
`C(previous_g)*C(d)` to use the previous stage's backward signal.
Stage union shares the named vertices. Plain multiplication of two
two-port terms would add **four** cross edges. The analysis circuit
adds `C("x")*C("f0","g0")` and exposes $`f_M,g_M`$. Synthesis adds
`C("f0")*C("g0")` and, with delays closed, exposes $`g_M,g_0`$.
[DSP I](sampled-filter.md) takes $M=1$, $`k_1=-a`$ and $`f_1=(1-a)x`$.

With identical initial delays, feeding analysis $`f_M`$ into synthesis
recovers every $`f_m,g_m`$ by descending substitution at a tick and
induction over ticks. Signal-flow reversal here means solving the same
relations for different ports. It does not reverse time or preserve
the directed graph. Mismatched initial delays can spoil reconstruction.

### 5.2. A constrained factorization algorithm

For zero initial state let $t$ denote formal delay. Write $`F_m,G_m`$
for the analysis polynomials from $x$, both initially 1. The transfer
matrix of each stage on the previous pair is

```math
A_k(t)=\begin{pmatrix}1&kt\cr k&t\end{pmatrix},\qquad
\begin{pmatrix}F_M\cr G_M\end{pmatrix}=A_{k_M}(t)\cdots A_{k_1}(t)\begin{pmatrix}1\cr 1\end{pmatrix}.
```

The [step-down recursion](https://www.uncini.com/dida/tsa/mod_tsa/Chap_4_Digitla_Filter_Audio_Appl.pdf#page=41)
gives an inverse problem for category equations. Fix the template above,
order $M$ and $`\lvert k_m\rvert\lt1`$. Require a forward polynomial of
degree at most $M$ and constant one. Inductively $`F_m(0)=1`$,
$`G_m(t)=t^m F_m(1/t)`$, so the coefficient of $t^m$ in $F_m$ is $k_m$.
Read that coefficient and solve

```math
F_{m-1}=\frac{F_m-k_mG_m}{1-k_m^2}.
```

The highest term cancels, the constant stays one, and reversing the
numerator at order $m$ gives $`G_m-k_mF_m`$. Hence each accepted step
inverts the stage, proving existence and uniqueness exactly when every
step passes the strict bound. Keep trailing zeros. Without a declared
order an extra zero stage leaves the forward map unchanged. Without
strictness $`k_2=-1`$ gives $`F_2=1-t^2`$ for **every** $`k_1`$.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.reflection_equations import (
...     analysis_equation, synthesis_equation, peel, port_basis, certify_synthesis)
>>> ks = peel((1, F(1, 3), F(-1, 3)))
>>> ks
(Fraction(1, 2), Fraction(-1, 3))
>>> pair = analysis_equation(ks).run({"x": (1, 0, 0)})
>>> pair["f2"], pair["g2"] == pair["f2"][::-1]
((Fraction(1, 1), Fraction(1, 3), Fraction(-1, 3)), True)
>>> synthesis_equation(ks, delayed=True).run({"f2": pair["f2"]})["g0"]
(Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))

```

Thus polynomial elimination discovers ordered gains and a concrete
factorization in a restricted graph grammar. Graph simplification alone
cannot recover the coefficients. Exchanging the gains here even changes
the final forward coefficient.

### 5.3. Which energy certificate survives composition?

Open the delays for one tick. Let $`c_m=1-k_m^2`$ and
$`w_j=\prod_{i=j+1}^M c_i`$. The synthesis matrix $T$ takes
$`(f_M,d_M,\ldots,d_1)`$ to $`(g_M,g_{M-1},\ldots,g_0)`$. At one stage
[DSP I's port lemma](../lean/LatticeFiltration/SampledFilter.lean)
with signed pole $`-k_m`$ gives, after common scaling for rational ports
(and by polynomial expansion over the reals),

```math
g_m^2+c_m f_{m-1}^2=f_m^2+c_m d_m^2.
```

Multiply by $`w_m`$ and sum. Interior forward terms cancel, leaving
$`T^{\mathsf T}WT=W`$ for $`W=\mathrm{diag}(w_M,\ldots,w_0)`$.
Closing the delays therefore conserves input energy **plus initial
storage** against reflected energy **plus terminal storage** on every
finite record. For strict coefficients $`W^{1/2}TW^{-1/2}`$ is orthogonal.
The raw FIR matrix $`A_k(1)`$ has column inner product $2k$.

Keep the strict bound. At zero initial state the reflected transfer in
synthesis is
$`r_M=G_M/F_M`$. Starting at $r_0=1$, write $s=t r_{m-1}$. Then

```math
r_m=\frac{k_m+s}{1+k_m s},\qquad
\lvert1+k_m s\rvert^2-\lvert k_m+s\rvert^2
=(1-k_m^2)(1-\lvert s\rvert^2).
```

Inductively $\lvert t\rvert\le1$ gives a nonvanishing denominator
and $`\lvert r_m\rvert\le1`$, with equality on the circle. This is the
scalar paraunitary (all-pass) channel. The reconstructed channel
$`1/F_M`$ generally lacks that property.

An output sign flip also preserves $W$. For a rewrite of the **linear**
open circuit, `certify_synthesis` checks the Gram identity and replays
the signed equations in ascending order on each basis column of a
candidate. The latter establishes exact map equality. Identically closing
the delays then preserves the state trajectory by induction.

### 5.4. The integral domain of a cascade

Write $`k_m=p_m/q_m`$ in lowest terms with $q_m\gt0$. The largest
integer input lattice with integral output is
$`L=\mathbb Z^{M+1}\cap T^{-1}\mathbb Z^{M+1}`$, using preimage.
Its index is

```math
[\mathbb Z^{M+1}:L]=\prod_{m=1}^M q_m^2.
```

**Why hidden fractions cannot cancel.** Given integral $`f_m,d_m,g_m`$,
the signed equation gives $`k_m f_{m-1}\in\mathbb Z`$. Substitute
$`f_{m-1}=f_m-p_m d_m/q_m`$ and multiply by $q_m^2$. Reduction modulo
$`q_m`$ gives $`q_m\mid p_m^2 d_m`$, hence $`q_m\mid d_m`$. Thus
$`f_{m-1}`$ is integral and $`q_m\mid f_{m-1}`$. Descend from $M$.
Conversely these two divisibilities at every stage suffice.

Choose $`\beta_m p_m\equiv1\pmod{q_m}`$, taking zero for modulus one.
For any integer $`f_m`$ the admissible choices are exactly

```math
d_m=q_m\beta_m f_m+q_m^2 z_m,\qquad z_m\in\mathbb Z.
```

Indeed this is precisely the condition on $`d_m`$ that makes
$`f_{m-1}`$ a multiple of $`q_m`$. Descending with free parameters
$`(f_M,z_M,\ldots,z_1)`$ gives a triangular basis with the asserted
determinant. This argument concerns one tick with arbitrary integer
old state. Requiring integral histories imposes additional conditions.

```pycon
>>> halves = (F(1, 2),)*2
>>> port_basis(halves)
((1, 2, 0), (0, 4, -4), (0, 0, 4))
>>> ports = synthesis_equation(halves)
>>> kernel = ports.observe(1)
>>> certify_synthesis(halves, kernel.operator), kernel.integral_source().index
(True, 16)
>>> kernel.apply((2, 0, 0))
(Fraction(1, 1), Fraction(1, 1), Fraction(2, 1))

```

For strict coefficients $T$ carries $L$ isometrically onto $TL$ in the
energy metric,
so the canonical stages correspond. But $(1,1,2)$ fails the first
divisibility on re-entry. Even two stages can lose the single-stage
invariance $TL=L$.

**A change of canonical order.** When every reduced denominator equals $q$, both
$`f_m`$ and $`f_{m-1}`$ are multiples of $q$ when $m\lt M$. Therefore
$`q^2\mid d_m`$, and those independent choices suffice below the top
pair. Thus $L$ splits orthogonally into the top binary lattice and
$M-1$ copies of $`q^2\mathbb Z`$ in the successive weighted coordinates.

For repeated $+1/2$, the top pair is DSP I's semistable block up to a
sign change. Its Gram determinant is 12. The other lines have squared
lengths $`16(3/4)^j`$ for $j=2,\ldots,M$. Sort these and the binary
block's scale $\sqrt{12}$ increasingly. This gives semistable orthogonal
quotients in strictly increasing slope order, hence the canonical
filtration. The line scale exceeds the block scale at $j=5$ and falls
below it at $j=6$. Two stages give a canonical plane. Six stages put
a line first.

```pycon
>>> from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
>>> from sympy import Matrix, diag
>>> B = Matrix(port_basis(halves))
>>> W = diag(1, F(3, 4), F(9, 16))
>>> canonical_small_filtration((B*W*B.T).tolist()).vertices
(0, 2, 3)

```

The multistage arguments are written proofs. The
[independent tests](../tests/test_reflection_equations.py) multiply
embedded two-port matrices and enumerate the image modulo one.

## 6. Does discretization respect composition?

### 6.1. What a sampled edge carries

Use finite-dimensional real systems with constant coefficients,
piecewise continuous input, prescribed initial state and clock $h\gt0$.
On a held interval report the state at the right endpoint, using
the just-held input for feedthrough. For $\dot z=Az+Bx$, variation
of constants gives the exact one-tick equation

```math
z'=E z+F x,\qquad
E=e^{hA},\qquad F=\int_0^h e^{(h-t)A}B dt .
```

Here the prime denotes the **next state**. For $\tau\dot y+y=x$
with $\tau\gt0$ this gives $`a=e^{-h/\tau}`$ and gain $1-a$.
Two-input histories agreeing only at the clock instants need not
have equal weighted integrals. For example, a positive triangular
pulse between two zero samples changes the final reading. The hold
is an explicit reconstruction assumption.

For $`a_2\ddot y+a_1\dot y+a_0 y=x`$, $`a_2\ne0`$, take $z=(y,\dot y)$,

```math
A=\begin{pmatrix}0&1\cr -a_0/a_2&-a_1/a_2\end{pmatrix},
\qquad B=\begin{pmatrix}0\cr 1/a_2\end{pmatrix}.
```

Two registers and the row-sum construction of section 2 realize the
sampled equation. The exponential entries need not be rational. A
factorization into real first-order differential factors requires
real roots. With a repeated root a Jordan term can survive. For
$`(1+\tau d/dt)^2y=x`$ the exact first step from rest on a unit hold
is $`1-(1+h/\tau)e^{-h/\tau}`$, obtained by driving the second section
with $`1-e^{-t/\tau}`$. A factorization must also transport initial
conditions. In a cascade with second time constant $`\tau_2`$,
$`u=y+\tau_2\dot y`$ is the intermediate state.

### 6.2. A necessary and sufficient test

For zero initial state let $H$ reconstruct held inputs and $P$ sample
interval endpoints. Write $\mathcal D(G)=PGH$. In a cascade, inserting
a hold at the internal wire gives

```math
\mathcal D(G_2G_1)-\mathcal D(G_2)\mathcal D(G_1)
=P G_2(I-HP)G_1 H .
```

Thus composition holds exactly when every discarded intersample
residual is invisible to the downstream sampled observation.
Piecewise constant intermediate signals suffice. For equality of
the **full state updates** of a strictly proper second block, the
corresponding one-step test for every allowed upstream state and
held input is

```math
\int_0^h e^{(h-t)A_2}B_2\big(u(t)-u(h)\big) dt=0 .
```

Subtract the two updates to see necessity and sufficiency. If the
condition holds on the reachable set it iterates from the chosen
initial states. For positive RC rates the first response to a unit
step from rest is strictly increasing and the second kernel strictly
positive. Hence the joint first reading is strictly **smaller** than
the separate one for every positive finite step. The extra hold uses
the endpoint as the drive for a whole tick, exactly the timing of
our discrete product.

Choose rates $r,mr$, integer $m\ge2$ and $`a=e^{-rh}`$. Integrate
$`u(t)=x+(u-x)e^{-rt}`$ against the second kernel. The coefficient on
$u-x$ is $`m(a-a^m)/(m-1)`$. The resulting rational circuit for rational
$a$ has a cross edge from the **old** first register.

```math
u'=au+(1-a)x,\qquad
v'=a^m v+c u+(1-a^m-c)x,\qquad c=\frac{m(a-a^m)}{m-1}.
```

```pycon
>>> joint, separate = held_pair(a, 2), cascade(a, a*a)
>>> joint.observe(1).apply((1,)), separate.observe(1).apply((1,))
((Fraction(1, 4),), (Fraction(3, 8),))
>>> ("A.delay", "cross") in joint.edges, ("u", "link1") in separate.edges
(True, True)

```

Here $h=\log(2)/r$. The [reference test](../tests/test_filter_equations.py)
independently diagonalizes the continuous generator over the rationals
for three rate ratios. In contrast to inserting a hold, an exact
constant state similarity commutes with sampling whenever the input
and observation maps are transported too. This follows termwise for
the matrix exponential and then by integration. A constant invertible
change of state need not preserve an integer grid.

### 6.3. Differencing and rational substitution

For an RC equation write $\rho=h/\tau$. On the interval with
fixed drive $x$, forward Euler uses the old state and gives
$a=1-\rho$. Backward Euler uses the new one and gives $a=1/(1+\rho)$.
Trapezoidal integration **of this held interval** averages the two
states and gives $a=(1-\rho/2)/(1+\rho/2)$. All three use gain
$1-a$. Only the forward step needs $0\lt\rho\lt2$ for strict
asymptotic stability among these three. These are quadrature choices.

A different compositional law holds for **zero-state rational transfer
functions**. With the same time convention in every factor, substitute
one rational expression for the differential variable $s$.

| Rule | Substitution using delay $t$ |
| --- | --- |
| Forward difference | $(1-t)/(ht)$ |
| Backward difference | $(1-t)/h$ |
| Bilinear or Tustin | $2(1-t)/(h(1+t))$ |

Each nonconstant substitution preserves sums and products in the
rational-function field. For a causal zero-start implementation require
each reduced factor regular at $t=0$ and use consistent sample alignment.
In particular the forward transfer uses a delayed input. Tustin for
the RC transfer gives numerator $\rho(1+t)$ over denominator
$(2+\rho)+(\rho-2)t$. It averages **neighboring inputs**, unlike the
single held value above. Applying the same backward difference twice
in the second-order equation gives $`(1-2t+t^2)/h^2`$. Replacing that
by a centered stencil while leaving other factors unchanged loses
the substitution proof. With zero past, every resulting denominator
with nonzero constant coefficient compiles by section 2. Equality
of rational products certifies neither internal states nor equality
to exact joint sampling.

See [ETH Zürich on the hold and sample operators](https://ethz.ch/content/dam/ethz/special-interest/mavt/dynamic-systems-n-control/idsc-dam/Lectures/Signals-and-Systems/2019/recitations/Recitation1.pdf)
and [Bemporad on finite differences and discretization](https://cse.lab.imtlucca.it/~bemporad/teaching/ac/pdf/AC2-03-Sampling.pdf).

## 7. What has been established?

### 7.1. Which equality can license a replacement?

| Relation | Required information | Separating example |
| --- | --- | --- |
| Evaluated edges | callback pairs | boundary repair leaves these unchanged |
| Upstream graph equality | operator, both exposures and frozen operations | raw and repaired joins differ |
| Contextual equality | also connector identities and literal dispatch | `I` and `I+I` fail substitution |
| Typed map equality | ordered ports, laws, timing, domain and codomain | same graph, different gains |
| External behavior | project internal witnesses, fix initialization | two cascades agree at rest |
| Transfer equality | all zero-start impulse coefficients for causal linear time-invariant systems | truncation passes a finite window only |
| State equivalence | invertible commuting state map | a lost mode can obstruct the square |
| Integral equivalence | map and inverse respect chosen grids | determinant two misses half a grid |
| Isometry | lattice bijection and metric pullback | change of units can preserve the flag alone |
| Canonical flag transport | corresponding saturated stages | the two admissible input flags have different ranks |
| Arithmetic test equivalence | same accepted words | integral tap changes can alter the signal |

These comparisons do not form one total order. With identical gate
laws and ordered ports, contextual equality suffices for identical
runs of well-formed circuits. A typed external proof can justify a
different graph only within contexts respecting its observations,
initialization and well-posedness requirements.

### 7.2. What remains of DSP I and the eight hypotheses?

The connection algebra encodes a stage inclusion or a feedback wire.
The decorated equations give causality, elimination and finite delay
polynomials. DSP I's endpoint and integral port conclusions then use
coprimality. Its record duality uses coordinate reversal and the
standard pairing. Its reflection threshold $3/5$ additionally uses
the particular energy Gram. None of those numerical conclusions
follows from the edge set.

| Hypothesis | Result in this chapter |
| --- | --- |
| H1 | Fixed-length scalar causal Toeplitz maps have a unique tap description. Unrestricted graph faithfulness fails. |
| H2 | Strict real Schur stages at fixed order factor and reconstruct in the paired-port grammar. The singular example loses uniqueness. |
| H3 | Equal behavior coexists with distinct integral state domains, even with genuinely integral accumulator realizations in the companion. |
| H4 | A change of canonical ranks obstructs a filtered lattice isomorphism. Isometric lattices can require different channel counts. |
| H5 | Energy checks compose with storage. Signed port laws are needed to certify the actual map. |
| H6 | The residual test is exact. Two ordinary RC factors already disprove unrestricted hold composition. |
| H7 | Smith lifting minimizes FIR test channels. Prefix constraints solve restricted order searches. No unrestricted optimization claim follows. |
| H8 | Exact and congruence kernels, the two corrections and the all-order sum quantify different losses. |

### 7.3. Evidence and limits

- [External results and formal comparisons](filter-equation-neighbors.md) provide context. These arguments establish no priority claim.
- [Lean](../lean/README.md#dsp-ii--filter-equations) checks specified graph, signal, state and arithmetic lemmas. It does not certify Python.
- The index, geometry, optimal channel count, order criteria, multistage and analytic derivations above are written proofs. Exact Python experiments check instances separately.
- [Signal tests](../tests/test_filter_equations.py), [reflection tests](../tests/test_reflection_equations.py), [inverse tests](../tests/test_delay_filtration.py) and [order tests](../tests/test_section_order.py) use direct convolution, matrix methods, finite images and explicit permutations. The existing congruence verifier bounds rank, rows and arithmetic sizes. The subset search is exponential. No floating-point, saturation or hardware claims are intended.
- [DSP III and later experiments](examples/sampled-systems.md#next-experiments) ask what survives a change of horizon, clock or arithmetic.
