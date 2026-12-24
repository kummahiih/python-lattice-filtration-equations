# DSP V · Which observations determine an ordered equation?

[Block inverse theorem](block-inverse.md) · [Sampled systems](examples/sampled-systems.md) · [Compiler](../src/lattice_filtration_equations/block_equations.py) · [Independent checks](../tests/test_block_equations.py) · [Lean](../lean/LatticeFiltration/BlockEquations.lean)

Suppose two inputs drive a register by adding twice the first
input and subtracting the second. Read both the **new** and the
**old** register. An extra output need not cost an extra register.
But what if we know only which histories give integral readings?

## 1. One graph reading both sides of a delay

Here is the complete wiring. A delay reads its old value at the
start of the tick and commits the new one at the end. There is one
common clock. Both output wires are sampled before the commit.

```pycon
>>> from fractions import Fraction as F
>>> from sympy import Matrix, eye, zeros
>>> from lattice_filtration_equations.block_equations import StateEquation, from_fraction
>>> from lattice_filtration_equations.filter_equations import C, boundary, evaluated
>>> from lattice_filtration_equations import context_equal
>>> eq = StateEquation([[1]], [[2,-1]], [[1],[1]], [[2,-1],[0,0]])
>>> raw = (C("x0")*C("g0") + C("x1")*C("g1") + C("s0","g0","g1")*C("u0")
...        + C("u0")*C("s0","y0") + C("s0")*C("y1"))
>>> term = boundary(raw, ("x0","x1"), ("y0","y1"))
>>> context_equal(term, eq.term), sorted(evaluated(term))
(True, [('g0', 'u0'), ('g1', 'u0'), ('s0', 'u0'), ('s0', 'y1'), ('u0', 's0'), ('u0', 'y0'), ('x0', 'g0'), ('x1', 'g1')])
>>> run = eq.run([(3,2), (4,5)], initial=(F(1,2),))
>>> [tuple(y) for y in run.outputs], [z[0] for z in run.states]
([(9/2, 1/2), (15/2, 9/2)], [1/2, 9/2, 15/2])
>>> eq.run([(4,5)], run.states[1]).outputs == run.outputs[1:]
True

```

The [upstream operators and solver](stream-equation-neighbors.md#1-what-a-rewrite-certificate-licenses)
supply the graph. The connector sees only pairs. Addition unions
operations, so the two output wires need distinct names. Subtraction
in `boundary` discards obsolete exposures. Arithmetic subtraction
uses a signed gain at `g1` and a sum at `u0`. A shared predecessor
feeds each consumer. Copying twice into the **same** sum would require
two labels. The ordered tuples live outside the exposed sets.

The compiler builds the rows of the stacked state and reading map.
Each nonzero entry selects one source and an optional gain. Equal
source-gain pairs share a gate. Equal nonsingleton sums share one
addition and use copy wires. Even a zero row gets a driver of gain
zero. Thus each source contributes its coefficient exactly once per
row. The only possible dependencies among rows are copies of earlier
rows. Cutting incoming delay edges gives an acyclic evaluation. The
[DSP II circuit](filter-equations.md) checks these arities and uses
the actual callback edges for its schedule.

Write $m,s$ for positive input and output widths, $r$ for the number
of scalar registers, possibly zero. The state at tick zero is any
$z\in\mathbb Q^r$. For column inputs $x_k$ the gate argument proves

```math
s_0=z,\qquad s_{k+1}=A s_k+B x_k,\qquad y_k=C s_k+D x_k.
```

Induction gives the unique solution. Restarting at $s_k$ on the
suffix reproduces every subsequent state and reading. For the formal
delay variable $t$, summing the state equation gives
$(I-tA)S=z+tBX$. The constant matrix is the identity, so inversion is
valid coefficientwise without an analytic stability assumption.

```math
Y=C(I-tA)^{-1}z+H X,\qquad H=D+t C(I-tA)^{-1}B.
```

In particular $H_0=D$ and $H_{j+1}=CA^jB$. At length $N$, block
$(i,j)$ of $T_N$ is $H_{i-j}$ for $i\ge j$ and zero otherwise.
Add the stacked $CA^iz$ to the product with the input word. The
arithmetic tower uses **zero** initial state and tests just this
external record. For fixed nonzero initialization the integral
solutions form either the empty set or a translate of the zero-start
lattice, by subtraction of solutions.

Conversely, for polynomial matrices $F,P$ with $P_0$ nonsingular,
`from_right_fraction` compiles $F P^{-1}$ by storing the past $h$
blocks of $u$, where $h$ bounds both degrees. Missing taps are zero.

```math
u_k=P_0^{-1}\left(x_k-\sum_{i=1}^{h}P_i u_{k-i}\right),
\qquad y_k=\sum_{i=0}^{h}F_i u_{k-i}.
```

Use zero prehistory for transfer semantics. Substitution of the first
row into the second gives the compiler's four matrices. In particular
the order $P_0^{-1}P_i$ matters. No integrality is imposed on $u$.
`from_fraction` takes $P=bI$. Every rational matrix regular at zero
has such a presentation by clearing common denominators.

## 2. Composition and the tests a context can make

For two compatible equations, `serial_wiring` takes disjoint copies,
adds one singleton product per matched pair, makes each downstream
input a wire and repairs the boundary. Whole-term multiplication
would connect **every** exposed pair.

```pycon
>>> serial = eq.serial_wiring(eq)
>>> sorted((u,v) for u,v in serial.edges if u.startswith("L.") and v.startswith("R."))
[('L.y0', 'R.x0'), ('L.y1', 'R.x1')]
>>> len(evaluated(C("L.y0","L.y1") * C("R.x0","R.x1")))
4
>>> eq.then(eq).observation(3) == eq.observation(3)**2
True

```

Eliminating the connecting wires gives `then` with state order
left, right and matrices

```math
A'=\begin{pmatrix}A_1&0\cr B_2 C_1&A_2\end{pmatrix},\qquad
B'=\begin{pmatrix}B_1\cr B_2 D_1\end{pmatrix},\qquad
C'=\begin{pmatrix}D_2 C_1&C_2\end{pmatrix},\quad D'=D_2D_1.
```

This preserves arbitrary paired initial states. At zero start the
transfer is $H_2H_1$. For independent parallel equations, take disjoint
union and concatenate each ordered interface, giving block direct
sums. Tying the drives by fan-out instead stacks the transfers.
Permuting boundary lists permutes rows or columns, even when the
upstream term is unchanged. With all signal paths passing through
an intermediate width $k$, normal rank is at most $k$. This bound
is attained for a nonzero numerical transfer by Smith reduction of an
integer-cleared polynomial numerator over $\mathbb Q[t]$, retaining
the nonzero diagonal and absorbing the scalar denominator into one
factor. Both factors remain regular at zero. For zero transfer an
empty interface suffices mathematically. The executable positive-width
grammar can pass a single zero wire instead. There is no guarantee
about intermediate integrality. Similarly guarded feedback solves
$w=F x+tG w$ by $(I-tG)^{-1}F$ at zero start. A soluble unguarded loop
still fails the circuit schedule.

**Postprocessing theorem.** Let $H,G$ have identical ordered
dimensions and be regular at zero. Test the final output after
**every** scalar rational row filter regular at zero, with all
machines started at zero. The accepted integer words agree at every
horizon in every such context exactly when

```math
G=uH,\qquad u\in\mathbb Q(t),\qquad
u,u^{-1}\in\mathbb Z[[t]].
```

A unit preserves and reflects every integral prefix. Conversely fix
an integer polynomial input column $v$. Testing all integer streams
of the form $v a$ gives precisely the
[DSP III column criterion](stream-equation-neighbors.md#2-exactly-what-can-a-downstream-test-recover)
for $Hv,Gv$. In particular the two vanish together and otherwise
are proportional by such a unit. Clearing a common scalar denominator
gives the same assertion on **every** vector over $\mathbb Q(t)$.
Thus the rule $Hv\mapsto Gv$ is well defined, linear and preserves
each line in the image. Its factors on two independent vectors agree
by testing their sum. Dependent nonzero vectors already agree by
linearity, and the zero map permits $u=1$. This proves the claim,
including deficient rank. Allowing an additional bypass from the
original input permits subtraction of the predicted signal and
arbitrary scaling, forcing exact transfer equality.

## 3. What can be minimized?

**Numerical registers.** Any fixed linear guarded circuit in this
grammar with $r$ scalar delays has an $r$-dimensional recurrence by
eliminating its instantaneous DAG. The converse is §1. At zero
start the minimum equals the rank of the strict block Hankel matrix
$J=(H_{i+j+1})$ for $0\le i,j\lt r$, using any known realization
of size $r$. This is the McMillan degree in the forward variable
$z=t^{-1}$, so a pure delay contributes even though it has no finite
pole in the delay variable. Here is the construction behind `minimal`.

Factor $J=OR$ with rows $CA^i$ and columns $A^jB$ in blocks. Every
realization gives the rank lower bound. Cayley–Hamilton ensures the
columns of $R$ span the reachable space, and the kernel of $O$
is the invariant invisible space. Quotient the former by its
intersection with the latter. Choose independent columns $L$ of $J$
and row indices $I$ making $J_{I,L}$ invertible. In the corresponding
basis of reachable classes the update is

```math
A_{\min}=J_{I,L}^{-1}(OAR)_{I,L}.
```

Apply the same coordinate extraction to the first block column for
$B_{\min}$, read the first block row on $L$ for $C_{\min}$ and keep
$D$. Rank zero retains only $D$. This proves attainment. The ranks
gained by successive reachability blocks count the controllability
indices at least that long, with the dual rule for observability.
Indeed $A$ maps one successive quotient onto the next, so the gains
decrease weakly. For `same_transfer`, check $D$ and as many strictly
past blocks as the **sum** of both register counts. Cayley–Hamilton
on the difference system proves sufficiency.

```pycon
>>> shared = from_fraction((Matrix([[1,-1],[1,-1]]),), (2,-1))
>>> compact = shared.minimal()
>>> shared.registers, compact.registers, compact.same_transfer(shared)
(2, 1, True)
>>> [tuple(y) for y in compact.run([(3,1), (2,-1)]).outputs]
[(1, 1), (2, 2)]

```

Each output alone needs one register, so duplicate independent
realizations cost two. The shared difference needs just one.
A rational state change $P$ sends the four matrices to
$PAP^{-1},PB,CP^{-1},D$ and the initialization to $Pz$.
Between minimal systems the transfer forces a unique such change.
Send each reachable generator to its counterpart. A dependency is
preserved since every future reading agrees and the target is
observable. The reverse construction is inverse. Outside minimality
the exact test for invertible realization changes is to solve the
linear intertwining equations and retain the nonsingular solutions.
If this set has positive affine parameter dimension and is nonempty,
it is infinite over the rationals by restricting the determinant to
a line through an invertible solution. An autonomous invisible
coordinate can be scaled arbitrarily. Changing its pole can even
destroy similarity while preserving transfer.

**Arithmetic registers.** The transfer $t^h I_m$ needs $mh$
numerical registers by Hankel rank. Its integral tests need none.
For any tower define the group of effects of an accepted past on
a silent future,

```math
V_{i,j}=K_i/\lbrace x\in K_i:(x,0^j)\in K_{i+j}\rbrace .
```

Its minimum generator count bounds the arithmetic register
requirement from below. Indeed the future readings modulo one factor
through the image of $K_i$ in the terminal state. This finitely
generated subgroup of $\mathbb Q^r$ has at most $r$ generators.

**Arbitrarily loose bound even for a coupled row.** For $h\ge2$ take

```math
H=(1,-1)/b,\qquad b=3-t+t^h.
```

For an accepted past, extend its output by zero. The discrepancy
between the input difference and $b$ times that output vanishes
through the past. Removing those ticks gives an integer polynomial
whose quotient by $b$ describes the future. Modulo integral
$j$-prefixes this lies in $\mathbb Z[t]/(b,t^j)$, a cyclic group of
order $3^j$ by triangularity and reduction modulo three. In fact an
input difference of three at the final past tick and zero earlier
attains that order. The coefficient of degree $k$ of $1/b$ has
denominator exactly $3^{k+1}$, since after scaling by this power
the recurrence gives one modulo three by induction. Hence every
$V_{i,j}$ for positive lengths needs **one** generator.

Yet the arithmetic minimum is $h$. The polynomial $b$ is monic with
prime constant term and has no root in the closed complex unit disk
by the triangle inequality. Any proper monic integer factorization
would give a factor with constant term of magnitude one, impossible
by the product of its root magnitudes. Thus $b$ is irreducible. Any
$r$-register competitor has a nonzero common integer denominator $q$
of degree at most $r$, clearing all numerator coefficients too, by
the adjugate formula. It accepts $q e_1$ forever, so $q/b$ is integral
as a series. Unless $b$ divides $q$, Bézout over the rationals and
clearing constants would make $c/b$ integral for a nonzero integer
$c$, contradicting the denominators just proved. The difference
followed by a scalar direct form of order $h$ realizes the bound.

**Signed gains.** In the [free copy and addition grammar](stream-equation-neighbors.md#3-how-many-gains-does-arithmetic-synthesis-cost)
$m$ charged gains always suffice by applying the one-gain theorem
to each column and adding outputs. This worst-case bound is sharp
even for arithmetic behavior. With $g$ charged gates, testing all
their readings over $N$ ticks imposes at most $gN$ characters.
The resulting domain lies inside the public domain by induction on
the schedule. Hence the public input quotient needs at most $gN$
generators, by finite abelian duality or Smith form. For $t^h I_m/2$
it needs $m(N-h)$ for $N\gt h$, forcing $g\ge m$. This argument
does not propose testing hidden gates as a replacement observer.
Tree cost, additions and sharing remain separate. In §1 one shared sum
saves two binary additions over computing the two three-term rows
separately. Factoring its fork by [equality saturation](equality-saturation.md)
can also reduce tree cost while keeping all edges and registers.

### 3.1. Which poles survive every arithmetic realization?

Here is a lower bound that adds costs from different input
directions. Put $R=\mathbb Q[t]$. Call a primitive irreducible
integer polynomial $f$ **essential** here if $|f(0)|\gt1$.
Choose one associate per factor, with positive leading coefficient.
Form the intrinsic submodule

```math
U=\lbrace v\in R^m:\text{some nonzero integer } c
\text{ satisfies } cv\in K_\infty\rbrace .
```

An accepted polynomial witness $P$ with stable constant basis gives
$K_\infty=P\mathbb Z[[t]]^m$ by the [inverse theorem](block-inverse.md).
Consequently $v\in U$ precisely when $P^{-1}v$ has no pole at any
essential factor. The same test with $Hv$ holds for **every** rational
realization of the tower. Indeed a scalar rational series regular at
zero admits a common integer multiple with integral Taylor coefficients
exactly when its reduced denominator has no essential factor. For
sufficiency invert factors with constant coefficient $\pm1$ and clear
rational constants. Conversely, if an essential factor survived,
Bézout as above would make $c/f$ integral for a nonzero integer $c$.
Reduce $f(c/f)=c$ modulo a prime dividing $f(0)$. The constant
term forces $c$ to vanish modulo that prime. Primitivity and the
power series domain over the residue field force $c/f$ to vanish
there too. Divide both by the prime and repeat to contradiction.

Localize at any essential $f$. Then $U_{(f)}$ consists precisely of
vectors over $R_{(f)}$ which $H$ maps into $R_{(f)}^s$. To see
sufficiency, clear the vector denominators and all other essential
poles of its image by a multiplier prime to $f$. For $P^{-1}$ this
identifies the same module with $P R_{(f)}^m$. Thus the quotient
records the **entire list** of positive local Smith–McMillan pole orders,
even for deficient rank. Indeed, diagonalize over the local ring
after clearing poles. A diagonal entry of valuation $-a\lt0$
imposes divisibility by $f^a$ and other entries impose nothing.
The local elementary divisors therefore agree across all realizations.

No other factors support $R^m/U$, since multiplying by the essential
part of $\det P$ clears all essential poles of $P^{-1}$. Smith
reduction over $R$ now gives the lower bound

```math
\delta=\dim_{\mathbb Q}(R^m/U)
=\sum_{f\ \mathrm{essential}}\deg(f) \mathrm{ord}_f(\det P)
\ \le\ \deg\det(I-tA)\ \le\ r.
```

In fact $v\mapsto Bv$ modulo $(I-tA)R^r$ has kernel contained in
$U$, since its kernel gives polynomial state response. The target
has dimension $\deg\det(I-tA)$ by Smith form. Localizing this map
shows even the **essential part alone** of that determinant has
degree at least $\delta$. For $I_m/b$ with $b=3-t+t^h$, $P=bI_m$
works by solving for the integral output word. The sharp lower
bound is $mh$, counting multiplicities.

For any constant integer input matrix $T$ with columns in $U$, let
$\rho_T$ be the minimum arithmetic registers when inputs are
restricted to $x=T w$ and $w$ ranges over integer words. Then

```math
r\ge\delta+\rho_T.
```

Indeed split the state by the coprime primary factors of its
characteristic polynomial, separating the factors reciprocal to the
essential ones. The separated summand has dimension at least $\delta$
and invertible update. Its contribution to $H T$ has no poles at
those factors since $H T$ is regular there and the complementary
summand has no such poles. It therefore is polynomial. It is also
bounded at infinity in the delay variable, by invertibility of the
update, and zero at zero. Thus it vanishes. The remaining states
alone realize the restricted transfer.

**Sharp mixed example.** For $\mathrm{diag}(1/b,t^j/2)$ with $j\ge1$
the first direction costs $h$ essential modes. On the second direction
$V_{j,j}$ has $j$ independent parity tests. Thus $h+j$ registers
are necessary and independent direct forms suffice. Even one output
attains that state minimum. Sum the readings, whose denominators
divide a power of three and two respectively. Their fractional parts
can cancel only when both vanish. This illustrates the
[general mixing theorem](block-characters.md).

```pycon
>>> from sympy import diag
>>> from lattice_filtration_equations.block_equations import from_right_fraction
>>> from lattice_filtration_equations.block_inverse import BlockBehavior
>>> p = (diag(3,2), diag(-1,0), zeros(2), diag(1,0))
>>> a = (diag(1,0), zeros(2), diag(0,1))
>>> pair = from_right_fraction(a,p).minimal()
>>> u = Matrix([[1,1]])
>>> thin = StateEquation(pair.A, pair.B, u*pair.C, u*pair.D)
>>> full = BlockBehavior.from_equation(pair)
>>> pair.registers, thin.registers, full.channels, full.equivalent(BlockBehavior.from_equation(thin))
(5, 5, 1, True)

```

## 4. Which reachable states stabilize?

At zero start `reachable_grid` gives a column basis for terminal
states under integer inputs. An optional full input basis applies
independently at each tick. The flags `terminal`, `internal` and
`external` impose, cumulatively, integral terminal state, every
state and every public output respectively. Stack the required
linear maps on the word, pull integrality back by the
[dual lattice calculation](block-characters.md), then map this
basis forward to the terminal state and normalize by clearing
denominators and column Hermite reduction. The rational span
without tests is the ordinary reachability space. Finite tests
preserve that span because only a finite-index subgroup of words
is lost. An integral terminal state need not remain integral on a
restart. For a prescribed future word, the autonomous term in §1
must be included in each required reading.

**Stabilization theorem.** Prescribe any compatible polynomial
behavior from [DSP V](block-inverse.md) on the input ports, with
witness $P$ and boundary length $M$. Use the actual external
behavior to impose all external tests, or $P=I,M=0$ for arbitrary
integer inputs. For now impose **no state integrality tests**.
Write $R_n$ for the group of possible terminal states after $n$
ticks. Prepending zero shows these groups increase. Put

```math
U_k=\sum_{0\le i\lt k}A^{k-1-i}B P_i,\qquad
\ell=\max(M+1,1+\deg P),\qquad
W=\sum_{j\ge0} A^j U_\ell \mathbb Q^m.
```

Then $R_n$ stabilizes exactly when the characteristic polynomial
of $A$ restricted to $W$ has integer coefficients. In that case
$R_{\ell+r}=R_{\ell+r+1}=\cdots$.

Indeed, peeling each accepted word gives independent integer
coefficients of shifted $P$ columns followed by a boundary word.
The terminal state contributions therefore satisfy

```math
R_n=R_M+\sum_{M\lt k\le n} U_k\mathbb Z^m
\quad(n\ge M),\qquad U_{k+1}=A U_k\quad(k\ge\ell).
```

An integral characteristic polynomial yields the bound by
Cayley–Hamilton. Conversely if $R_n$ stabilizes, the subgroup
generated by all late contributions lies inside one finitely
generated free abelian group. It is itself free of finite rank,
spans $W$ and is invariant under $A$, so in its basis the restriction
is integral. The zero space has characteristic polynomial one.

```pycon
>>> def external(q):
...     return q.reach_stabilizes(external_behavior=BlockBehavior.from_equation(q))
>>> shared.reach_stabilizes(), external(shared), external(compact)
(False, False, True)
>>> [shared.reachable_grid(n, external=True).det() for n in range(1,5)]
[1/2, 1/4, 1/8, 1/16]
>>> [compact.reachable_grid(n, external=True).det() for n in range(1,5)]
[2, 2, 2, 2]

```

Equal transfers can therefore disagree on external-history
stabilization. The invisible common mode retains arbitrarily fine
denominators. With integral terminal states the groups always
stabilize by the ascending chain condition in $\mathbb Z^r$. See the
[separate stopping certificate](block-inverse.md) for bounding
intermediate denominators. If every state must be integral, one
equality of consecutive groups suffices under the same per-tick
input and observation constraints, since the next group is obtained
by the same guarded transition each time.

## 5. Evidence and comparisons

[BlockEquations.lean](../lean/LatticeFiltration/BlockEquations.lean)
defines rational matrices by finite dot products and proves additivity,
uniqueness, exact restart and both state and output convolution
identities for arbitrary dimensions and initialization. The graph
compilation, rank, integral behavior and stabilization arguments
above are written mathematics. [Tests](../tests/test_block_equations.py)
independently substitute nilpotent matrix shifts, replay matched
wiring and enumerate a small reachable example modulo four.

- [Baez and Erbele](https://arxiv.org/abs/1405.6881)
  present linear relations using ordered ports and direct sums.
  [Bonchi, Sobociński and Zanasi](https://discovery.ucl.ac.uk/id/eprint/1561409/)
  give equational semantics on streams. [Fong, Rapisarda and Sobociński](https://arxiv.org/abs/1510.05076)
  allow an infinite past. Here we retain a first tick, an explicit
  initial state and the actual upstream connector. In the sense of
  [Willems](https://homes.esat.kuleuven.be/~sistawww/smc/jwillems/Articles/JournalArticles/2007.1.pdf), hiding
  internal variables and restricting manifest variables are distinct.
- The numerical construction belongs to classical
  [Ho–Kalman realization](https://doi.org/10.1524/auto.1966.14.112.545).
  Compare [Rosenbrock](https://books.google.com/books/about/State_space_and_Multivariable_Theory.html?id=cxhxQgAACAAJ)
  on polynomial system matrices and [Kailath, chapter 6](https://books.google.com/books?id=ggYqAQAAMAAJ)
  on multivariable matrix fractions. [Forney](https://doi.org/10.1137/0313029)
  uses minimal polynomial bases exposing controllability indices.
  A polynomial witness here instead records **accepted inputs**.
  Unimodular equivalence over a rational polynomial ring can already
  rescale an integral port.
- [Rouchaleau and Sontag](https://sontaglab.org/FTPDIR/rouchaleau_sontag_minimal_realizations_noetherian_domains_jcss_1979.pdf)
  consider state modules and maps over the chosen ring. Here rational
  signals may leave the integer grid. Even the question of which
  reachable groups stabilize changes when a hidden coordinate is
  removed. No claim of historical priority is intended.
