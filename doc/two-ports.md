# CLXXV — The least interior determinant for a two-port law

A direct edge of conductance one, two edges of conductance two in
series, and a unit square with opposite terminals all have effective
conductance one. An integer voltage drop of one works on the direct
edge. It forces a half-integer at every midpoint in the other two.
Even where the last two agree on all allowed drops and currents,
their interior groups differ.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.port_lattices import port_lattice
>>> from lattice_filtration_equations.two_ports import TwoPort, realize, same_ports
>>> line = port_lattice(2, (0, 1), [(0, 1, 1)])
>>> path = port_lattice(3, (0, 2), [(0, 1, 2), (1, 2, 2)])
>>> square = port_lattice(4, (0, 2), [(i, (i+1) % 4, 1) for i in range(4)])
>>> line.response == path.response == square.response
True
>>> [(p.index, p.interior_factors) for p in (line, path, square)]
[(1, ()), (2, (4,)), (2, (2, 2))]
>>> TwoPort.from_network(path) == TwoPort.from_network(square)
True

```

Run `python -m lattice_filtration_equations.two_ports`.
[Implementation](../src/lattice_filtration_equations/two_ports.py) ·
[Tests](../tests/test_two_ports.py) · [Prior divisibility result](theta-source-index.md#two-vertex-divisors)

## State the law before composing

Take [the connected positive integer networks of CLXXIV](port-lattices.md)
with two distinct terminals. Fix the current direction from left to right.
Write $x$ for the left potential minus the right one. Constant shifts are
free. The symmetric response has zero row sums and positive energy on
nonconstant data, so it is determined by one reduced fraction $p/q\gt0$.
The admissible drops form $m\mathbb Z$ for a unique positive period $m$,
the index of the boundary lattice. The current is $px/q$. Its integrality
requires $q\mid m$. Write $m=qd$, so the allowed currents form
$pd\mathbb Z$.

For disjoint interiors, the composition rules follow by matching the
actual readings.

* **Parallel.** Identify both pairs of terminals. The new conductance is
  the sum, and the period is the least common multiple of the two periods.
  Both lifts must exist at the same drop.
* **Series.** Identify the right terminal of the first network with the
  left terminal of the second, and hide this vertex. Currents must agree.
  For conductances $r_i$ and periods $m_i$, put $J=\mathrm{lcm}(m_1r_1,m_2r_2)$.
  The new resistance is $s=1/r_1+1/r_2$. The period is $Js$.
  Indeed, for any current in $J\mathbb Z$, both drops are integral
  multiples of their respective periods. Subtract the first drop from
  the left potential to obtain the unique integral middle potential.
  Conversely, every integral lift gives such a current.

```pycon
>>> two = TwoPort(2, 1)
>>> half = TwoPort(1, 1).series(TwoPort(1, 1))
>>> two.series(two) == half.parallel(half) == TwoPort(1, 2)
True
>>> TwoPort(1, 2).series(TwoPort(1, 3))
TwoPort(conductance=Fraction(1, 2), period=12)

```

The series rule is relational composition on pairs of potential and
oriented current. [PortLaws.lean](../lean/PortLaws.lean) checks its abstract
associativity by exchanging existential witnesses. The category
expressions below record the wiring only. Their exposed left interface
is `.sinks` and the right one is `.sources`.

```pycon
>>> from lattice_filtration_equations.semantics import context_equal
>>> direct, middle = same_ports()
>>> sorted(direct.sinks), sorted(direct.sources)
(['left'], ['right'])
>>> (direct.sinks, direct.sources) == (middle.sinks, middle.sources)
True
>>> context_equal(direct, middle)
False

```

Neither category multiplication nor repeated graph edges assign
conductances. Equality of evaluated port laws is a separate test.

## Exact realization and minimum

**Claim.** For coprime positive $p,q$ and each $d\ge1$, the possible
interior determinants at law $(p/q,qd)$ are exactly the positive
multiples of $qd^2$. The same claim holds with parallel edges replaced
by one edge carrying their summed weight.

**Lower bound.** The current domain has index $q$. The gap between that
domain and the liftable one has order $d$. Apply the divisibility in
[CLXXIV](port-lattices.md#how-much-obstruction-is-visible). The two-port
case also follows from a [theorem on two-vertex divisors](theta-source-index.md#two-vertex-divisors).

**Start at conductance one.** For $d=1$ use a single unit edge.
For $d\ge2$ put two branches in parallel.

1. A path of $d$ unit edges has period $d$, conductance $1/d$ and
   determinant $d$. Its successive potential differences are equal.
   The tridiagonal interior determinants satisfy $D_0=1$, $D_1=2$,
   $D_j=2D_{j-1}-D_{j-2}$, so $D_{d-1}=d$.
2. A two-edge path with conductances $1,d-1$ has a single interior
   diagonal $d$, conductance $(d-1)/d$ and period $d$ by the weighted mean.

The two branches have disjoint interiors. The conductances add to one,
the period stays $d$ and the block determinant is $d^2$. For comparison,
using $d$ edges of equal conductance $d$ in series also gives the law
$(1,d)$ but has determinant $d^d$.

**Euclidean steps.** Assume the current law is $(p/q,qd)$ with
determinant $qd^2$. Adding one unit edge in parallel changes $p$ to
$p+q$ and leaves the period and interior unchanged. Adding one unit
edge in series changes $q$ to $q+p$. The common currents have step
$pd$, so the new period is $(q+p)d$. Eliminating the old interior
leaves the former terminal with diagonal $1+p/q$. Thus the determinant
multiplies by $1+p/q$ and becomes $(q+p)d^2$.

Subtracting the smaller of $p,q$ from the larger preserves their gcd
and strictly decreases their sum. The terminal pair is $(1,1)$.
Reverse the steps to construct every required law. A leaf attached
to a port by an edge of integer weight $h$ copies that port, draws
zero current and multiplies the interior determinant by $h$. This
realizes every multiple and completes the proof.

```pycon
>>> law = TwoPort(F(3, 5), 15)
>>> law.current_step, law.minimum_determinant
(9, 45)
>>> graph = port_lattice(*realize(law))
>>> TwoPort.from_network(graph) == law, graph.determinant
(True, 45)
>>> graph.basis, graph.current_basis
(((15, 1), (0, 1)), ((5, 1), (0, 1)))

```

The constructor compresses consecutive parallel additions and rejects
outputs above 32 vertices. The mathematical construction has no size
cutoff. The optimization concerns the determinant, without minimizing
vertices or edges. Local Lean checks the equal-step path, the series
arithmetic and Euclidean induction under explicit closure hypotheses.
The network interpretation and sharp construction are proved here.
[CLXXVI](boundary-theta.md) goes beyond static response by varying a
uniform mass and comparing the resulting integer lattices.
