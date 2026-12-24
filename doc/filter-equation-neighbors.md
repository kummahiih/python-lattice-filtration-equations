# Which signal-flow results apply to category equations?

[DSP II](filter-equations.md) · [Sampled systems](examples/sampled-systems.md) · [DSP I sources](../neighbors.md#sampled-systems-and-digital-filters)

The first test for importing a theorem about diagrams is to check what
happens at a shared boundary. There are three different operations here.

## 1. Making connections, matching wires and eliminating variables

The pinned [term algebra](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/term.py)
connects each ordinary exposed source on the left to **every** ordinary
exposed sink on the right. Two wires in series usually require a
specified pairing. Also, the unrestricted product can fail associativity.
Here the middle term exposes a pass-through on just one side.

```pycon
>>> from category_equations import from_operator
>>> I, O, C = from_operator()
>>> a, b, c = C("x"), C(I)*O, C("y")
>>> ((a*b)*c).evaluate()
>>> (a*(b*c)).evaluate()
x -> y
>>> I == I+I, I*O == (I+I)*O
(True, False)

```

See `unbalanced_assoc_counterexample` and `identity_zero_counterexample`
in [GraphAlgebra.lean](../lean/GraphAlgebra.lean).
The [upstream search](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/category_equations/analysis.py)
uses syntax to explore factors. Even a successful graph comparison
needs a [context check](equality-saturation.md) before substitution.
A callback collecting edges establishes no law for signal values.

A **PROP** uses natural numbers as objects counting ordered wires.
Serial composition matches positions, and parallel composition places
the wire lists side by side. [Baez and Erbele, Theorems 2 and 4](https://math.ucr.edu/home/baez/control.pdf)
present finite-dimensional linear maps and linear relations over a
field using signal-flow generators. Choosing coordinates gives the
wire-count description. Their addition and copying are typed arrows.
Upstream union is idempotent and can collapse two copies of an edge.

**A restricted translation.** Fix finite records over a field. Give
each component a linear relation on its ports, represent every wire
by equality, and keep internal names private. The full solution space
is the intersection of the inverse images of those subspaces under
coordinate projections. Project onto ordered external ports. For two
systems sharing only a paired boundary, a witness for the joined system
restricts to two witnesses with the same boundary value. Conversely
those witnesses glue because all other internal names are disjoint.
This proves relational composition. With disjoint names, placing systems
in parallel gives the direct sum. Zero initialization is linear.
Fixed nonzero initial conditions generally require affine relations.
These are written statements about the **decorated** systems. They
give no unrestricted interpretation of `*` as categorical composition.

## 2. Feedback changes with the time domain

- [Joyal, Street and Verity](https://doi.org/10.1017/S0305004100074338)
  axiomatize trace, including sliding and yanking.
  [Goncharov and Schröder](https://arxiv.org/abs/1802.08756) restrict
  trace to guarded cycles. Closing a wire by existential quantification
  gives a relation. Proving that it gives a total function needs more.
  A delay on every loop with initial registers supplied allows induction
  by ticks. This alone proves no family of trace axioms.
- [Rutten](https://ir.cwi.nl/pub/4113) treats memory and feedback by
  coinduction on streams. A state map commuting with output and
  successor for every input relates states with equal future behavior.
  Its graph is a bisimulation even when the map misses integer states.
- [Bonchi, Sobociński and Zanasi](https://discovery.ucl.ac.uk/id/eprint/1561409/)
  give a complete equational calculus for their stream semantics.
  [Bonchi, Piedeleu, Sobociński and Zanasi, §4, Theorem 2](https://arxiv.org/pdf/2002.08874)
  prove full abstraction for affine circuits with operational tests.
  Here contextual equality retains literal dispatch and exposed graph
  data. It need not identify circuits with identical signal behavior.
- [Willems](https://homes.esat.kuleuven.be/~sistawww/smc/jwillems/Articles/JournalArticles/2000.2.pdf)
  eliminates latent variables to describe manifest behavior.
  [Fong, Rapisarda and Sobociński](https://arxiv.org/abs/1510.05076)
  model interconnected discrete linear time-invariant systems on
  **bi-infinite** trajectories. Their shift is invertible. A finite
  zero-filled delay kills a last-tick impulse. The two shift laws
  cannot both hold on the same nonzero record space.

## 3. What an integer realization demands

[Kalman](https://epubs.siam.org/doi/10.1137/0301010) relates impulse
responses to the controllable, observable part of a realization.
[Forney](https://epubs.siam.org/doi/10.1137/0313029) uses minimal
polynomial bases to factor rational transfer matrices. Both the choice
of a state grid and the cost of a graph expression are extra data.

[Sontag, Definitions 1.1–1.2 and Theorem 2.5](https://sontaglab.org/FTPDIR/lat.pdf)
classifies minimal-rank realizations over a commutative Noetherian
integral domain by a lattice of invariant submodules of a finitely
generated torsion module. Here *lattice* describes an order by
inclusion. Over the integers the state update must preserve the state
module. In contrast, any autonomous matrix preserving a full Euclidean
lattice has an integer matrix in a lattice basis. Its characteristic
polynomial is monic integral, so every rational eigenvalue is integral.
Thus a pole of $1/2$ rules out **every** invariant full state lattice
for the two-section cascade in DSP II. Its arithmetic questions concern
designated grids and the inputs that meet them.

**An integral contrast, by direct calculation.** Fix a positive integer
$m$. Seek all free rank-one integer realizations whose impulse response
is $m$ at every tick. Use zero start, post-update observation and no
separate feedthrough. Write $s'=a s+b x$ and $y=c s'$ with integer
coefficients. The first two readings force $cb=m$ and $cab=m$, hence
$a=1$. Changing the sign of the state if needed leaves exactly

```math
x\longmapsto d x\longmapsto s'=s+d x\longmapsto (m/d)s',
\qquad d\gt 0,\quad d\mid m.
```

These are three typed components, a gain, an accumulator and a gain.
All divisors work by summation. A linear state map from choice $d$ to
choice $e$ must send $d$ to $e$ by the input equation. Multiplication by
$e/d$ works for both update and observation. It is integral precisely
when $d\mid e$, then has image index $e/d$, and is unimodular only
for $d=e$. For $m=6$, choices two and three admit no integral map in
either direction. The reachable group in each case is $d\mathbb Z$,
so restricting to reachable states restores an isomorphism. This
elementary divisor order illustrates why specifying the state module
matters even for an accumulator.

Here is the wiring for six. The two gain labels carry their factors.
Read `add` as summing its two inputs, `copy` as duplicating its input and
`delay` as storing a sample, initially zero. Both occurrences of `copy`
refer to the same vertex. The two `O` terms hide the loop's boundaries.

```pycon
>>> def six(d):
...     assert d in (1, 2, 3, 6)
...     path = C('x')*C(f'in{d}')*C('add')*C('copy')*C(f'out{6//d}')*C('y')
...     return path + O*C('copy')*C('delay')*C('add')*O
>>> six(2) == six(3), six(2).sinks, six(2).sources
(False, {'x'}, {'y'})
>>> six(2).evaluate()
add -> copy
copy -> delay
copy -> out3
delay -> add
in2 -> add
out3 -> y
x -> in2

```

## 4. Factoring a filter and certifying energy

- [Arm's IIR synthesis equations](https://arm-software.github.io/CMSIS-DSP/v1.17.1/group__IIR__Lattice.html)
  subtract the reflected delayed backward signal in the forward step.
  [Smith's step-down procedure](https://www.dsprelated.com/freebooks/filters/Step_Down_Procedure.html)
  extracts the last reflection coefficient from a normalized real
  denominator and uses its reversal to lower the order.
  [Kailath, Bruckstein and Morgan](https://www.sciencedirect.com/science/article/pii/0024379586901783)
  derive Schur and Levinson factorizations for positive definite
  Toeplitz data using lossless transmission lines. An arbitrary graph
  has neither that positivity nor those polynomial coefficients.
- [Willems, Part I, Definition 2](https://homes.esat.kuleuven.be/~sistawww/smc/jwillems/Articles/JournalArticles/1972.1.pdf)
  separates stored energy from supplied energy.
  [Vaidyanathan and Mitra](https://authors.library.caltech.edu/records/fwqj7-b9q51)
  terminate orthogonal multiports in delays.
  [Vaidyanathan's FIR cascades](https://authors.library.caltech.edu/records/djrha-etj28)
  use lossless stages, and his [multirate banks](https://authors.library.caltech.edu/records/7d66q-kmn98)
  reconstruct up to delay. For finite observations one must account
  for terminal storage. Even two lossless maps can differ by a sign.
- [Daubechies and Sweldens, Theorem 7](https://cm-bell-labs.github.io/who/wim/papers/factor/factor.pdf)
  factor complementary filter pairs via Laurent-polynomial lifting
  steps and scaling. A triangular shear can have determinant one
  without preserving norms, and a rational shear can miss the integer
  grid. Perfect reconstruction, isometry and integrality need separate
  checks.
- [Zero-order hold and Tustin conversion](https://www.mathworks.com/help/control/ug/continuous-discrete-conversion-methods.html)
  make different promises. The former assumes staircase drive.
  An intervening analog output can vary within a step even when the
  original input is held.

## 5. Formalization and priority

The [upstream Lean lemma](https://github.com/kummahiih/python-category-equations/blob/77fe468c8b05159eb74de25540d649afc9f26395/lean/CategoryEquations.lean)
uses functions and products. See [local Lean coverage](../lean/README.md)
for graph semantics and DSP. Relevant external Mathlib results include
[`Matrix.toLin'_mul`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/ToLin.html),
[`geom_sum_mul` and `mul_geom_sum`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/GeomSum.html),
[`ZLattice.comap`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Module/ZLattice/Basic.html)
and [the covolume ratio for nested lattices](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Module/ZLattice/Covolume.html).
They are comparison points only. This project retains its Lean build
without Mathlib.

Signal-flow semantics, realization up to state change, arithmetic
obstructions over rings and lossless factorizations all have precedents.
The local contribution is to check exactly which of these conclusions
survive the concrete connector, observation, grid and metric choices
in DSP II. This comparison establishes no priority claim.
