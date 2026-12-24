# DSP III · Which observations determine an equation?

[DSP III](stream-equations.md) · [Sampled systems](examples/sampled-systems.md) · [DSP II comparisons](filter-equation-neighbors.md) · [Lean scope](../lean/README.md)

A graph rewrite can shorten a term while leaving every register in
place. A different circuit can reduce the state dimension while
preserving just the integral tests. What if the next user of that
circuit connects another filter to it?

## 1. What a rewrite certificate licenses

On 24 December 2026 the upstream default
[`master` at 6f392eb](https://github.com/kummahiih/python-category-equations/tree/6f392ebdc70c21d07a80016ee78b831e5eac78aa)
differed from the
[1.1.0 pin](https://github.com/kummahiih/python-category-equations/tree/77fe468c8b05159eb74de25540d649afc9f26395)
only by project history in the README. Upstream
[`main` at f9fd84e](https://github.com/kummahiih/python-category-equations/tree/f9fd84e2018e4a9354a45dd47d2aa92a836422d1)
has an older search implementation. The examples below use the pin.

- [`term.py`](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/term.py)
  forms every ordinary exposed source-to-sink pair in a product.
  Union and discard act on interfaces and frozen operations. Discarding
  a branch can remove a shared exposure. Duplicating an operation by
  union leaves a single copy.
- [`category.py`](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/category.py)
  compares the connector, exposures and operations. Evaluation invokes
  the frozen callbacks. The [local contextual check](equality-saturation.md)
  also retains connector identities and literal dispatch, including
  the difference between `I` and `I+I`.
- [`analysis.py`](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/analysis.py)
  keeps structurally distinct search states. `get_route` can return a
  near miss. `Equal.factor_diagram` reconstructs a chain or a one-layer
  diamond with boundary checks. It is an optional search move.
  The [local solver](structure-aware-symbolic-solver.md) can also
  propose factorizations from neighborhoods. A
  [certified transformation](certified-transformation.md) checks
  the replacement independently of the criterion that suggested it.

Here the upstream reconstruction and local search agree on a bypass. The local cost counts an
ordinary binary operator and each singleton leaf as one unit.

```pycon
>>> from fractions import Fraction as F
>>> from category_equations.analysis import Equal
>>> from lattice_filtration_equations import saturate, context_equal
>>> from lattice_filtration_equations.filter_equations import C, I, O, Circuit, Gate
>>> raw = C("x")*C("g")*C("y") + C("x")*C("y")
>>> factored = Equal.factor_diagram(raw, I, O, C)
>>> factored
C(x) * (C(g) + I) * C(y)
>>> result = saturate(raw, mode="plain", max_rounds=3)
>>> result.original_cost, result.cost, result.verify(), context_equal(factored, result.expression)
(9, 7, True, True)
>>> def read(g, term):
...     gates = {"g": Gate("gain", g), "y": Gate("sum")}
...     return Circuit(("x",), ("y",), gates, term).run({"x": (2,)})["y"][0]
>>> for g in (F(-1, 2), F(1, 2)):
...     print(read(g, raw), read(g, result.expression), read(g, result.expression)/3)
1 1 1/3
3 3 1

```

Read across a row. Changing the term preserves the solution with
the given decoration. Read down the columns. Changing the decoration
gives gains $1/2$ and $3/2$. Both accept precisely the even words at
every length. Adding a gain of $1/3$ after the output separates them
on input 2. Thus arithmetic equality alone fails as a rule of
substitution in typed contexts.

## 2. Exactly what can a downstream test recover?

**Postprocessing criterion (written argument).** Let $h,g$ be rational
transfer columns with one input, the same ordered outputs and no pole
at zero. Use zero start throughout. Allow **every** rational row $r$
regular at zero as a downstream filter. Test only its scalar output
for integrality on every tick. The two columns have identical
admissibility for every $r$ at every horizon precisely when

```math
g=u h,\qquad u\in\mathbb Q(t),\qquad
u, u^{-1}\in\mathbb Z[[t]].
```

These rows are available using copies, scalar rational filters and
a sum. Multiplication by such a unit preserves and reflects integral
prefixes, proving sufficiency. Conversely, if $rh=0$, then $rg=0$.
Otherwise scaling $r$ by a rational constant would make the first
nonzero impulse coefficient of $rg$ nonintegral. Interchanging $h,g$
gives the reverse implication, including the all-zero case.

Choose $h_j\ne0$. Taking the row that computes $h_j g_i-h_i g_j$
proves $g=u h$ with $u=g_j/h_j$. The first nonzero ticks of $g_j$
and $h_j$ coincide, since a scaled projection can distinguish
different ticks. Write $h_j=t^d a$, $g_j=t^d b$ with $a,b$ regular
and nonzero at zero. Postprocess coordinate $j$ by $1/a$. The first
column now gives pure delay, so testing impulses forces every
coefficient of $b/a$ to be integral. Using $1/b$ proves the other
direction.

Allow also a bypass from the original input. For each coordinate
subtract the predicted $h_j x$ via a separate copy of the input.
Arbitrary rational scaling of that residual detects any difference.
Indistinguishability in this larger class is exactly transfer equality.
No graph identity follows. This argument changes the allowed tests
in a controlled way, as distinct from the operational contexts of
[Bonchi, Piedeleu, Sobociński and Zanasi, §4](https://arxiv.org/pdf/2002.08874).

## 3. How many gains does arithmetic synthesis cost?

The answer depends strongly on the permitted wiring. Count each signed
rational gain other than $+1$ once. Allow free wires, fan-out and
addition of distinct predecessors. Subtraction still needs a negative
coefficient. Registers are counted separately.

**One-gain realization (written argument).** Every scalar-input bank
of integer polynomials $A_i/B$ of degrees at most $r$ with $B(0)\ne0$
has an exact numerical implementation using $r$ delays and at most
one gain. Thus for any proper admissible family realized by such a
bank, one is optimal. Without gains, induction on the clock preserves
integers at every gate. For the all-accepted family a wire suffices.

Normalize signs so $B(0)\gt0$. Let $t$ denote delay. Choose a large
positive integer $q$ and change the delay variable by

```math
u=\frac{t}{1-qt},\qquad
\widetilde P(u)=(1+qu)^r P\left(\frac{u}{1+qu}\right).
```

The coefficient of degree $j$ in the transformed denominator is

```math
b_j=\sum_{i=0}^j B_i\binom{r-i}{j-i}q^{j-i}.
```

It has positive leading coefficient in $q$, so doubling $q$ eventually
makes **all** $b_j$ strictly positive. Compute a chain of delayed
signals and close the single gain equation

```math
w_j=t(w_{j-1}+q w_j)\quad(1\le j\le r),\qquad
w_0=-\frac{1}{b_0}\left(x+\sum_{j=1}^r b_j w_j\right).
```

All cycles contain delays. Since $w_j=u^j w_0$, the signal
$x+\sum b_j w_j$ vanishes. For one numerator with transformed
coefficients $a_j$, choose an integer $c\ge1$ with $cb_j\ge a_j$
for every $j$. The output is

```math
c x+\sum_{j=0}^r(cb_j-a_j) w_j
=-\sum_{j=0}^r a_j w_j
=\frac{\widetilde A(u)}{\widetilde B(u)}x
=\frac{A(t)}{B(t)}x.
```

This handles mixed signs and even a zero row. Every nonnegative
integer multiplier can use copies and additions. A doubling uses
two distinct predecessors because a duplicate edge disappears under
union. The sole signed gain is $-1/b_0$. Applying this construction
to a bank already optimal for registers and channels preserves those
counts. It can greatly increase coefficient sizes and additions.

**A conflict under a restricted grammar.** Suppose instead we must
use one scalar direct form. Normalize both polynomials by the
constant denominator coefficient and negate the feedback taps.
Use a shared delay line and a separate gain per nonzero tap other
than $+1$, without factoring sums. The register order is the larger
polynomial degree. Consider the two arithmetic tests

```math
\frac{1}{B},\qquad \frac{1}{(1-t)B},\qquad
B=2-t-t^2-t^3,\qquad (1-t)B=2-3t+t^4.
```

First difference and prefix summation are inverse over integral
words at every length. The tests agree arithmetically. Any equivalent
scalar transfer $A/C$ with integer data accepts the input polynomial
$C$ at every length, so $C/B$ must have integral Taylor coefficients.
The cubic $B$ has no rational root and is primitive. By the
[denominator lemma below](#4-which-classical-results-transfer), it
must divide $C$ over the rationals. Thus the least order is three.
At order three the normalized denominator is forced, giving three
fractional feedback coefficients. The even-input test at tick zero
forces a fourth fractional coefficient in the drive. The second test
uses only three gains at order four. Hence no order-three optimum
minimizes this restricted gain count.

The [compiler](../src/lattice_filtration_equations/stream_equations.py)
uses unit numerator in these examples. It keeps a gain of $+1$ as an
explicit wire-equivalent gate. The tuple below counts delays, charged
gains and sum vertices.

```pycon
>>> from lattice_filtration_equations.stream_equations import StreamBank
>>> short = StreamBank(((1,),), (2, -1, -1, -1))
>>> sparse = StreamBank(((1,),), (2, -3, 0, 0, 1))
>>> def costs(circuit):
...     gates = tuple(circuit.gates.values())
...     return (sum(g.kind == "delay" for g in gates),
...             sum(g.kind == "gain" and g.factor != 1 for g in gates),
...             sum(g.kind == "sum" for g in gates))
>>> single = short.one_gain()
>>> costs(short.circuit), costs(sparse.circuit), costs(single)
((3, 4, 1), (4, 3, 1), (3, 1, 30))
>>> short.certifies(single), short.certifies(sparse.circuit), short.circuit.term == single.term
(True, False, False)

```

The numerical certificate uses the polynomial degree bound. It
asserts neither state-grid transport nor any fixed-point accuracy.
Compare [Saramäki and Bhattacharya](https://www.eurasip.org/Proceedings/Eusipco/2002/articles/paper458.pdf),
who count shifts and additions or subtractions with signed-digit
coefficients and consider specification tolerances. Our unit delay
shifts time. It does no binary scaling of amplitudes.

## 4. Which classical results transfer?

### From connections to signals

[Baez and Erbele](https://math.ucr.edu/home/baez/control.pdf) describe
linear maps and linear relations in terms of generators and relations.
The ordered, matched wires of a PROP require extra structure here.
The [restricted translation in DSP II](filter-equation-neighbors.md#1-making-connections-matching-wires-and-eliminating-variables)
works by gluing witnesses with private internal coordinates.
[Joyal, Street and Verity](https://doi.org/10.1017/S0305004100074338)
axiomatize trace. [Goncharov and Schröder](https://arxiv.org/abs/1802.08756)
give guarded versions. Our gate criterion proves unique solutions by
time induction. It supplies no general trace on Python terms.

[Willems](https://homes.esat.kuleuven.be/~sistawww/smc/jwillems/Articles/JournalArticles/2000.2.pdf)
distinguishes manifest from latent variables.
[Fong, Sobociński and Rapisarda, §2](https://arxiv.org/pdf/1510.05076)
study complete behaviors on two-sided trajectories. Here trajectories
have a first tick. Testing integer outputs and then forgetting them
gives a subgroup of integer inputs. Knowing that subgroup for
infinite inputs can still lose the *time of rejection*. Compare a half
gain with a delayed half gain. Both require all stream entries to be
even, but only the first tests the final sample of a finite word.

### From numerical outputs to machines

[Schützenberger, §III](https://igm.univ-mlv.fr/~berstel/Mps/Travaux/A/1961-4DefinitionFamilyAutInfCtl.pdf)
connects automata and rational series. For the Hankel criterion see
Fliess, *Matrices de Hankel*, J. Math. Pures Appl. 53 (1974),
197–222, as explained by [Reutenauer, §7](https://reutenauer.math.uqam.ca/wp-content/uploads/2024/05/Fliess.pdf).
[Rutten, Theorems 5.3–5.4, 6.2 and 7.3](https://arxiv.org/pdf/0807.4073)
relates rational streams, finite-dimensional systems, stream circuits
and weighted automata over a field. Here a single letter counts ticks.
For impulse coefficients $h_k$, the matrix for register cost has
entries $h_{i+j+1}$, with channel coordinates stacked. The shift by
one removes feedthrough. A constant gain needs no register.

[Kalman](https://epubs.siam.org/doi/10.1137/0301010) isolates the
controllable and observable part determined by numerical input-output
data. [Forney](https://epubs.siam.org/doi/10.1137/0313029) obtains
polynomial matrix fractions from minimal bases over rational functions.
These statements concern specified values. Our character coefficients
live in the additive group $\mathbb Q/\mathbb Z$. Multiplication by $1/2$
fails to respect representatives. Field rank becomes relevant
only after a choice of rational lifts and generating tests. For example
adding an arbitrary integer impulse sequence to a test changes none of
the lattices and can give infinite Hankel rank. Ones at square indices
and zeros elsewhere have unbounded zero runs followed by another one,
which no fixed eventual linear recurrence can reproduce.

[Nerode's finite-state viewpoint](https://doi.org/10.1090/S0002-9939-1958-0135681-9)
suggests a different experiment. Histories reaching the same discrete
state must accept exactly the same continuations. This necessary
condition works over the unbounded integer alphabet, too. A rational
register can hold infinitely many distinguishable values.

### From finite characters to a uniform denominator

- [Rossmann, Corollary 4.3](https://torossmann.github.io/files/cyclic.pdf#page=12)
  counts finite-index ideals in a truncated polynomial ring using the
  nilpotent action of multiplication by the variable. In [DSP II](delay-filtration.md)
  reversing a character turns the adjoint clock into multiplication by
  $t$. DSP III must also respect truncation from every longer word.
- [Nakayama's lemma, part 11](https://stacks.math.columbia.edu/tag/07RC)
  lifts generators modulo a nilpotent ideal. This explains the finite
  quotient by the shifted characters. A compatible sequence of
  generating tuples gives formal taps. The
  [Noetherian property of power series rings](https://stacks.math.columbia.edu/tag/0306)
  concerns ideals inside the ring. It cannot by itself turn taps in a
  quotient-valued module into rational functions.
- [Wood, §2.3, Theorem 5](https://ring-theory-japan.com/ring/oldmeeting/2011/report2011/27WOOD.pdf)
  characterizes finite Frobenius rings by a generating character.
  For $R_N=\mathbb Z[t]/(B,t^N)$, $B(0)\ne0$, one such additive
  character is the coefficient of degree $N-1$ of $f/B$ modulo one.
  Indeed, if it vanishes on all multiples $t^j f$, every coefficient
  through degree $N-1$ is integral, so $f=0$ in $R_N$. This is why a
  simultaneous annihilator of several numerators has the order of the
  quotient by their **joint** ideal. Multiplying individual scalar
  index corrections would count overlapping tests twice.
- **Denominator lemma.** [Fatou, pp. 369–370](https://link.springer.com/article/10.1007/BF02418579),
  in [Garoufalidis, Lemma 4.1](https://people.mpim-bonn.mpg.de/stavros/publications/newton.polytope.recurrent.pdf#page=6),
  gives every rational series with integer coefficients an integer
  polynomial fraction with constant denominator coefficient one.
  Hence any primitive irreducible denominator factor with constant
  coefficient of magnitude greater than one must cancel, by polynomial
  divisibility and Gauss's lemma. The condition in DSP III concerns
  all the tests a family admits, even when the particular numerical
  impulse response used to find the family is forgotten.

### Grids, factorizations and clocks

[Sontag, Theorem 2.5](https://sontaglab.org/FTPDIR/lat.pdf) orders
minimal-rank realizations over a commutative Noetherian domain using
invariant submodules. Our rational state may leave the integer grid.
[Studenmund, §3](https://doi.org/10.4171/CMH/354) identifies partial
automorphisms agreeing on a finite-index subgroup in the abstract
commensurator. Keeping the domain *before* that identification retains
the intermediate integrality cost of a path. Separately,
[Grayson, Corollary 1.29](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=14)
uses ordered semistable quotients to certify a canonical flag. Such a
certificate records no choice of clock.

[Kailath, Bruckstein and Morgan](https://www.sciencedirect.com/science/article/pii/0024379586901783)
derive Schur and Levinson factorizations from transmission lines for
positive definite Toeplitz data. [Vaidyanathan](https://authors.library.caltech.edu/records/7d66q-kmn98)
treats perfect reconstruction with decimation.
[Daubechies and Sweldens, Theorem 7](https://cm-bell-labs.github.io/who/wim/papers/factor/factor.pdf)
give a Laurent-polynomial lifting factorization. A reconstruction
delay changes the finite arithmetic observation, as the delayed half
gain shows. [Akiyama, Frougny and Sakarovitch](https://perso.telecom-paristech.fr/jsaka/PUB/Files/RBNS-rev.pdf)
study rational-base digits. Here the inputs range over all integers
even when a small digit set represents quotient classes.

[Herbst, Chapter 3](https://www-vlsi.stanford.edu/people/alum/pdf/2106_Herbst_FPGAEmulationOfAnalogCircuits.pdf#page=24)
derives a sampled RC update under a specified hold.
[Yue, Thunberg and Gonçalves](https://arxiv.org/abs/1605.06973)
study nonunique matrix logarithms in system identification.
Increasing record length at a fixed clock supplies no intermediate
samples or values of an internal signal between ticks.

## 5. Formalization and priority

The [upstream Lean identity](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/lean/CategoryEquations.lean)
concerns functions into products. See [local Lean coverage](../lean/README.md)
for graph, guarded solution and arithmetic proofs. Relevant external
Mathlib declarations include
[`PowerSeries.coeff_trunc`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Trunc.html),
[`AddChar.doubleDualEmb_bijective`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/FiniteAbelian/PontryaginDuality.html)
for finite abelian groups and
[`nonempty_sections_of_finite_inverse_system`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/CofilteredSystem.html)
for compatible choices. The character API uses circle-valued
characters, requiring a comparison to residues modulo one.
[Mathlib's Nakayama lemmas](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Nakayama.html)
cover more general modules. None are added as dependencies.

The classical results above supply numerical realization, duality and
algebraic tools. The local question fixes a different observable, one
integer acceptance predicate at **each** prefix length. DSP III joins
these tools to reconstruct equations from that observable and identifies
which tests can distinguish the reconstructions. The postprocessing and
gain arguments here are written derivations. The doctests check
particular examples. No claim of historical priority follows.
