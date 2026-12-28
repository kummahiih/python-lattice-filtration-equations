# Two lattices for the same observation

[CCXXI — Cutoff recovery](cutoff-recovery.md) ·
[Earlier examples](overlap-information.md) ·
[Comparisons with the literature](../neighbors.md#choosing-observations)

Suppose two measurements of four states both split them into two pairs.
They have the same number of answers, the same error count and the same
canonical ranks. Does combining them help? If the pairs coincide we gain
nothing. If they cross we can identify every state. Here is how to keep
enough structure to calculate the difference.

## The order of information

Write $R\preceq S$ if equality of $S$ implies equality of $R$.
Identify readings that determine one another. We obtain the partitions
of the state space $X$, with finer partitions higher. Every partition
is realized by reading the block that contains the state.

- The join reads $(R,S)$. Its blocks are the nonempty intersections.
- The meet keeps what each reading can supply on its own. Connect
  two states when they agree on either reading and take connected
  components. Any common answer stays constant along these paths,
  and the component label itself is available from either side.

A particular menu of sensors need not contain either operation.
Allowing tuples closes it under joins. The target $q$ is recoverable
exactly when $q\preceq R$. In [the example with switches](overlap-information.md#start-with-the-question),
the shared middle variable supports a deduction even though the
meet of the two comparison readings on the full binary cube is trivial.

## An integer lattice of recoverable functions

For finite nonempty $X$, give $\mathbb Z^X$ its ordinary coordinate
metric. Define

```math
L_R=\lbrace f:X\to\mathbb Z\mid R(x)=R(y)\Rightarrow f(x)=f(y)\rbrace.
```

This is a lattice inside a **fixed** ambient lattice. Membership
tests recovery of an integer-valued target. For other targets test
their class indicators. Each fiber $B$ contributes its indicator
$\mathbf 1_B$. The indicators are an orthogonal integral basis since
each function has one integer value per fiber. The lattice is saturated
because division by a nonzero integer preserves the defining equalities
whenever the result is integral.

**Proposition.** The assignment preserves and reflects order.
Moreover

```math
L_{R\wedge S}=L_R\cap L_S,\qquad
L_{R\vee S}=\mathrm{span}_{\mathbb Z}\lbrace fg:f\in L_R,\ g\in L_S\rbrace,
```

using pointwise products. Indeed inclusion of the lattices carries
each fiber indicator across, so an $S$-fiber cannot cross an $R$-boundary
when $L_R\subseteq L_S$. The converse follows by substitution. For the
meet use the path description. For the join multiply indicators to get
each intersection exactly. The same intersection appears as `A - (A - B)`
on bare category labels. Graph multiplication has its own meaning.

**What an ordinary sum misses.** On the four binary pairs, reading the
first and the second coordinate gives two rank-two lattices sharing the
constants. Their sum has rank three. The joint record gives rank four.
Every function of the form $u(i)+v(j)$ satisfies the rectangle equality
$f(0,0)+f(1,1)=f(0,1)+f(1,0)$. The product $ij$ violates it.

There is an exact test beyond a rectangle. Form a bipartite graph on
the attained left and right answers, with one edge for each nonempty
joint fiber. An integer function constant on the joint fibers belongs
to $L_R+L_S$ exactly when its values have alternating sum zero around
every cycle. Necessity follows by cancellation. For sufficiency choose
one potential zero per component. Along a spanning tree set the next
potential to the edge value minus the current one. Every remaining edge
closes an even cycle, so its sum is correct too. Everything stays integral.

In particular, with $e$ edges, $v$ vertices and $c$ components, the
quotient $L_{R\vee S}/(L_R+L_S)$ is free of rank $e-v+c$. Subtract
the fitted tree values. The arbitrary residuals on the non-tree edges
give quotient coordinates, since the free choice of a component's
first potential cancels at every edge. A forest needs only sums.

## Three observations can leave an index of two

Ask whether every joint integer target is a **sum of functions of
pairs**. Here are sixteen possible triples of readings. The three
digits denote the three observations. Every attained pair has exactly
two extensions. Draw an edge between them. The generator for a pair
answer is the sum of the two corresponding coordinate units.

```pycon
>>> from lattice_filtration_equations.cutoff_recovery import fibers, profile
>>> points = "000 001 011 012 020 022 101 102 110 111 120 122 200 202 210 212".split()
>>> edges = []
>>> for i in range(3):
...     groups = fibers(points, lambda p: p[:i] + p[i+1:])
...     assert profile(points, lambda p: p[:i] + p[i+1:]) == {2: 8}
...     edges.extend(tuple(g) for g in groups.values())
>>> path = "000 001 101 111 110 120 020 000".split()
>>> all((a, b) in edges or (b, a) in edges for a, b in zip(path, path[1:]))
True
>>> reached = {"000"}
>>> for _ in points:
...     reached |= {p for e in edges if reached.intersection(e) for p in e}
>>> reached == set(points)
True

```

Every generator has even coordinate sum. Thus the indicator of 000
cannot be obtained. Yet adding the seven edge generators on the displayed
cycle with alternating signs gives **twice** this indicator. In the
quotient by the pair functions, adjacent units are negatives of one
another. Connectivity gives a single generator, the odd cycle kills
its double, and parity shows that it survives. The quotient is exactly
$\mathbb Z/2\mathbb Z$. Check all invariant factors independently.

```pycon
>>> from sympy import Matrix, ZZ
>>> from sympy.matrices.normalforms import invariant_factors
>>> incidence = Matrix([[int(p in e) for e in edges] for p in points])
>>> [abs(int(d)) for d in invariant_factors(incidence, domain=ZZ)] == [1]*15 + [2]
True

```

Each pair lattice is saturated on its own. Their sum has full rank
but squared covolume four. Over the rationals the obstruction vanishes.
This concerns **adding** results of pairwise calculations. Simply
keeping all the pair records recovers the triple immediately. The
support is a [unitrade](../neighbors.md#choosing-observations), meaning
each coordinate line contains zero or two points.

The [CCXXII extension](record-torsion.md) tests arbitrary integer
targets, realizes odd and multiple invariant factors, and compares
equal quotients with different canonical ranks.

## Reading unresolved pairs from the canonical filtration

Let $m_s$ count fibers of size $s$. In the indicator basis the
squared lengths are exactly the sizes. At length squared $s$ the
canonical rank increases by $m_s$ and the quotient squared covolume
is $s^{m_s}$. Thus the ranks and quotient volumes recover the
histogram, including which stage represents singletons. This is a
different lattice from the marked arrival axes in [CXCIV](probability-root.md).

The histogram determines both the number of indistinguishable pairs
and the mean size of the candidate list at a uniform state.

```math
D(R)=\sum_s m_s\binom{s}{2},\qquad
\mathbb E |R^{-1}(R(x))|=1+\frac{2D(R)}{|X|}.
```

Count pairs within each fiber for the first formula. Each fiber of
size $s$ contributes $s^2$ to the sum of list lengths. For an arbitrary
target, the number of unresolved labels is exactly
$D(R)-D(R\vee q)$, since the second term counts just the pairs already
sharing the target. For an extra reading take the difference of these
counts before and after the join. Splitting a fiber into sizes
$a_1,\ldots,a_k$ gains $k-1$ ranks and removes
$\sum_{i\lt j}a_i a_j$ cutoff pairs. This distinguishes rank gain
from pair gain.

```pycon
>>> from lattice_filtration_equations import canonical_filtration
>>> from lattice_filtration_equations.cutoff_recovery import (
...     root_tests, two_step, unresolved)
>>> xs = range(25, 122)
>>> tests = root_tests((13, 15, 25))
>>> profile(xs, tests[25])
{1: 91, 2: 3}
>>> sizes = [len(g) for g in fibers(xs, tests[25]).values()]
>>> gram = [[d if i == j else 0 for j in range(len(sizes))] for i, d in enumerate(sizes)]
>>> [(s.rank, s.det_squared) for s in canonical_filtration(gram)]
[(0, 1), (91, 1), (94, 8)]
>>> def D(read):
...     return sum(m*s*(s-1)//2 for s, m in profile(xs, read).items())
>>> D(tests[25]), D(lambda x: (tests[25](x), tests[15](x)))
(3, 1)
>>> len(list(unresolved(xs, tests[25], tests[15])))
2

```

Hence the flag predicts how many pairs survive. Which next reading
will remove them still requires their labels or equivalent joint data.
The opening two-pair example gives the obstruction. Even the full
individual histograms cannot distinguish coincident pairs from crossing
pairs. The indicator construction also occurs for event classes in
[the jump lattice](probability-root.md#what-changes-when-we-saturate-the-jump-lattice).
Here the classes come from an arbitrary record and the target can vary.

## Additive observations on an integer lattice

Now the **states themselves** form a Euclidean integer lattice $L$.
Take homomorphisms $r_i$ into abelian groups. The joint kernel
$K_J=\bigcap_{i\in J}\ker r_i$ contains exactly the invisible
differences. More information makes this lattice smaller. Joint
readings intersect kernels. The common information corresponds to
their sum, since each step along a path adds an element of one kernel.

For an additive target recovery is equivalent to
$K_J\subseteq\ker q$. Necessity follows by comparing each element to
zero. Sufficiency follows by taking differences. The resulting map is
defined on the attained image. Extension to the full output group is
a separate question. For example $2x$ recovers $x$ on $2\mathbb Z$,
but no additive endomorphism of $\mathbb Z$ divides every even integer
by two.

An extra reading $r$ changes $K$ to $K'=K\cap\ker r$. Its exact gain
is the quotient $K/K'\simeq r(K)$ by the first isomorphism theorem.
Free rank measures independent unbounded directions. When the index
is finite, every old coset splits into $[K:K']$ cosets, and the
covolume in that span increases by this factor. For a uniform finite
quotient the gain in bits is $\log_2[K:K']$. For target-specific
information use $q(K)/q(K')$, the reduction of possible answer
differences. Raw volumes across different ranks have no such index law.

### Equal information counts, different geometry

On the standard plane compare $x\bmod2$ with $(x+y)\bmod2$.
Their kernels have bases $((2,0),(0,1))$ and $((1,1),(1,-1))$.
Both have rank two, index and covolume two and cyclic quotient of order
two. The first flag has a proper intermediate line. The second enters
together. The joint kernel is $2\mathbb Z^2$, with quotient by it in
the ambient lattice a product of two groups of order two. The same
index four for $4\mathbb Z\times\mathbb Z$ gives a cyclic quotient.

```pycon
>>> for g in ([[4, 0], [0, 1]], [[2, 0], [0, 2]], [[4, 0], [0, 4]]):
...     print([(s.rank, s.det_squared) for s in canonical_filtration(g)])
[(0, 1), (1, 1), (2, 4)]
[(0, 1), (2, 4)]
[(0, 1), (2, 16)]

```

The flag detects the unequal costs of the hidden directions in the
chosen metric. It does not settle target recovery without the embedding.
Exchanging $x$ and $y$ preserves the first kernel up to isometry but
changes whether the reading determines $x\bmod2$.

### Why adaptive selection cannot help here

**Proposition.** On the whole lattice, with exact additive readings
and target, every attained leaf of a successful deterministic adaptive
tree gives a globally sufficient fixed list.

Take the tests on that path. Every point in the coset of the reached
point by their joint kernel follows exactly the same path, by induction
on the answers. Success makes the target constant on that entire
coset. Subtract the reached point to get the kernel criterion globally.
With fixed nonnegative test costs, even the cheapest reached leaf costs
at least the optimum fixed list. The argument needs only translation
invariance of the equality relations, as in the
[Lean lemma](../lean/LatticeFiltration/ObservationRecovery.lean).

A promise on states can break this conclusion even for coordinate maps.

```pycon
>>> states = [(0,0,0), (0,1,0), (1,0,0), (1,0,1)]
>>> coordinates = {i: lambda x, i=i: x[i] for i in range(3)}
>>> two_step(states, 0, coordinates)
{0: 1, 1: 2}

```

Deleting any fixed coordinate leaves two states differing only there.
The first coordinate tells us which other coordinate can vary. Here the
tree sees just part of each coset, as happens with the restricted
candidate sets in the [sieve experiment](cutoff-recovery.md).

## What can several weak estimates prove?

Each bound on a set of possible states can eliminate some target
conflicts. The intersection proves the target if it is nonempty and
contains no conflicting pair. The individual sizes of the sets do not
tell us which conflicts survive. For a quantitative example with
subspaces, a bound on the mean overlap gives a lower bound on new
dimensions **for every span already chosen**. Iteration then makes
the remaining error decay down to a floor set by the other estimates.
The [two checks of the shortened Alpöge–Claude argument](overlap-audit.md)
show exactly where this needs a projection inequality, positive type
or arithmetic input. A finite partition cannot supply those hypotheses.
