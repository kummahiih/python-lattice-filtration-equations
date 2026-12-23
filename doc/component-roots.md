# CCV — Compiling a sieve equation by strong components

[Previous chapter · CCIV](category-equation-roots.md) · [Compiler](../src/lattice_filtration_equations/component_roots.py) · [Executable checks](../paper/category-equations/check_components.py)

**Given one compatible assignment, how can we find its entire switch lattice without listing the simple cycles?** Count the vertices and internal arcs of each strong component. For the prime sieve this gives a linear decision test. We can also construct either an ordinary category equation or three assignments forcing an extra root within the same bound.

This chapter develops [CCIV, Theorem 3 and Corollary 2](../paper/category-equations/category-equations.pdf). It uses the exact labelled law and the original incidence bits. The six published articles and their claims are unchanged.

## Two switches at 169

Keep the hub edges fixed. An active prime satisfies $p^2\le N$. Each composite child $j\le N$ chooses exactly one active prime divisor $a_j$. The frame $U$ contains every eligible incidence $(p,j)$. A base selection $A$ consists of the chosen incidences. Its fibre comprises all such selections with the same total at each named parent. For the exact law of CCIV these totals are the named prime degrees minus one. The input supplies a feasible base. Finding it from margins alone is a separate problem.

At 169, give priority to the first group meeting the child's options. Resolve the five ties as follows.

```pycon
>>> from lattice_filtration_equations.component_roots import (
...     compile_sieve, prime_eligibility, sieve_decision)
>>> from lattice_filtration_equations.discard_roots import ForcedRoot
>>> from lattice_filtration_equations.semantics import context_equal
>>> groups = ({2}, {3, 13}, {5, 7, 11})
>>> ties = {39: 3, 117: 13, 35: 5, 77: 7, 55: 11}
>>> def choose(j, options):
...     first = next(g.intersection(options) for g in groups if not g.isdisjoint(options))
...     return ties.get(j, min(first))
>>> base = frozenset((choose(j, ps), j) for j, ps in prime_eligibility(169).items())
>>> program = compile_sieve(169, base)
>>> [sorted(s) for s in program.components]
[[2], [3, 13], [5, 7, 11]]
>>> program.gram_diagonal, 2 ** len(program.blocks)
((4, 6), 4)
>>> frame, evaluate = program.equation()
>>> other = base ^ program.blocks[0]
>>> program.accepts(other), context_equal(evaluate(other), frame.C())
(True, True)
>>> program.accepts(base - {(3, 39)})
False

```

The component on 3 and 13 exchanges children 39 and 117. The other switch sends child 35 from 5 to 7, child 77 from 7 to 11 and child 55 from 11 to 5. Each leg removes one incidence and adds another. The four roots share the same stationary lattice. Their differences generate a lattice with Gram $\mathrm{diag}(4,6)$.

## The component test

For each alternative $q\ne a_j$ draw the arc $a_j\xrightarrow{j}q$. Retain the child label even on parallel arcs. Count internal arcs with multiplicity. For a strongly connected component with $s$ vertices and $t$ internal arcs, the test is

```math
s=1\quad\text{or}\quad (s\in\lbrace 2,3\rbrace\ \text{and}\ t=s).
```

**Why this decides the whole fibre.** Orient chosen incidences from parent to child and the other incidences from child to parent. A change preserves all margins precisely when it takes equally many incoming and outgoing edges at every vertex. Following edges until a vertex repeats finds a simple directed cycle in any nonempty balanced change. Removing it preserves balance. Conversely any edge-disjoint union of such cycles is balanced. A nonempty proper subset of a simple cycle cannot be balanced since each selected edge forces its successor.

Contracting each chosen incidence gives the labelled arcs above. Every simple cycle on parents lifts uniquely by replacing a leg with $(a_j,j),(q,j)$. Its children are distinct because their chosen parents are distinct. Projection reverses this construction. A cycle lies in one strong component.

For any two distinct active primes $p,q$, the child $pq\le N$ has exactly these two options. Thus every pair of vertices is adjacent in at least one direction. In a strong component of size at least two each vertex has positive internal indegree and outdegree. Equality $t=s$ forces a single directed cycle. This can cover all pairs only at sizes two and three. If $t\gt s$, the search below constructs overlapping lifts, proving rejection.

On acceptance, distinct components have disjoint lifts since each child has just one chosen parent. Write the lifts as $B_1,\ldots,B_c$. By the balanced decomposition every root has the unique form

```math
A\triangle\bigcup_{i\in I} B_i,\qquad I\subseteq\lbrace1,\ldots,c\rbrace.
```

The $2^c$ roots give the difference lattice a basis of signed switches $\mathbf 1_{A\triangle B_i}-\mathbf 1_A$. Each vector is a root difference, and every root difference is their integral combination. Disjoint supports make them orthogonal with squared lengths $\lvert B_i\rvert=2s_i$. The equation below proves sufficiency on all flat selections. The criterion therefore gives the same answer for every base of a fixed fibre.

## Finding an obstruction without a Hamiltonian cycle

Use two iterative depth-first searches for Kosaraju's strong components. Retain the first search tree and finish ranks $r$. An arc $u\to v$ is a back arc precisely when $r(u)\lt r(v)$, since $v$ must then be an active ancestor on discovering the arc. A back arc and the tree path from its head to its tail form a fundamental cycle. A tree path joining two vertices of a strong component stays inside it, as every intermediate vertex can reach the start through the end.

For a component with more arcs than vertices, proceed as follows.

1. If there is a forward or cross arc $e$, complete it with one simple return path by breadth-first search inside the component. This cycle contains a back arc $b$, since ranks cannot decrease all the way around. The fundamental cycle of $b$ shares $b$ and excludes $e$. This works also for an extra copy of a tree arc.
2. Otherwise all arcs are tree or back arcs. Start any simple cycle at minimum tree depth. Its first back arc must close the cycle because it returns to a vertex already on the path. Thus every simple cycle is fundamental. Lift each fundamental cycle in turn, recording the first owner of each incidence. Stop at the first reused incidence. Different arcs with the same child can share a chosen incidence even when their heads differ.

**Why a branching sieve component must fail in step 2.** Its search tree is a path. Two separate branches would have a cross arc between them by pairwise adjacency. Every nonconsecutive pair on the path has a back arc since forward arcs were excluded. On four consecutive vertices, the arcs from the third to the first and fourth to the second produce cycles sharing the middle tree arc. On three vertices the last-to-first arc uses both tree arcs in its fundamental cycle, so an extra back arc repeats one of them. On two vertices every extra back arc repeats the sole tree arc.

For arbitrary eligibility maps the pairwise adjacency premise can fail. The general `compile_fiber` therefore accepts longer single cycles and also completes step 2 when no incidence repeats. Two cycles sharing only a parent are allowed. The short count test in `sieve_decision` always generates the prime sieve itself.

### What the exception certifies

For distinct overlapping lifts $L,R$, raise `ForcedRoot` with witnesses and forced selection

```math
(A,\ A\triangle L,\ A\triangle R),\qquad W=A\triangle(L\cap R).
```

All three witnesses have the prescribed margins. Their coordinatewise majority changes exactly the bits in both lifts. The intersection is a nonempty proper subset of a simple incidence cycle, so $W$ violates a margin. Every ordinary equation in this model accepts the majority of any three roots. Each port or arrow sees at most two input bits, and some one of the three inputs agrees with the majority on that pair. This rules out a direct equation. To verify the certificate, check eligibility, child and parent totals, and the vote. No graph search is required.

```pycon
>>> def example(n):
...     return frozenset((3 if j == 6 else min(ps), j)
...                      for j, ps in prime_eligibility(n).items())
>>> [sieve_decision(n, example(n)) for n in (12, 18)]
[True, False]
>>> try:
...     compile_sieve(18, example(18))
... except ForcedRoot as error:
...     print(sorted(j for row in error.witnesses for p, j in row if p == 3 and j % 6 == 0))
...     print(sorted(j for p, j in error.forced if p == 3 and j % 6 == 0))
[6, 12, 18]
[]

```

At 18 the arcs from 2 to 3 labelled 12 and 18 share the return arc labelled 6. The majority assigns all three children to 2. This obstruction concerns the specified margins. Other fibres at 18 can be singletons.

## A sparse ordinary equation

Use flat constants on one connector, $Z=C()$, $Y=\Delta(X,A)$, $F=\bigcup_i B_i$ and $R=Y-F$. Make a sealed mask $H$ by connecting the incidences of each block in cyclic frame order, including the closing arrow. Use $Z$ for an empty sum. Let $K$ be a fixed singleton from the frame, or $Z$ on an empty frame. Write $T\wedge H=T-(T-H)$ and $\mathrm{seal}(T)=Z\ast T\ast Z$.

```math
D=F-Y,\qquad ((D\ast(F-D))\wedge H)+\mathrm{seal}(R\ast K)=Z.
```

The cut detects a transition from unchanged to changed. A cyclic binary list has no such transition precisely when it is constant. The marker column vanishes precisely when $R$ is empty, which holds automatically on an empty frame. Hence all and only unions of full blocks can change.

The [CCIV API](../paper/category-equations/api_roots.py) retains the full cut $(U-Y)\ast Y$ and square $R\ast R$ through `equation(sparse=False)`. Restricting the cut to $F$ preserves every masked arrow since both endpoints lie in $F$. Replacing the square by one column preserves emptiness but can change the arrows on a nonroot. The [Lean relation model](../lean/LatticeFiltration/ComponentRoots.lean) proves this equivalence under the mask and marker hypotheses. The graph proof above and Python implementation are separate. `accepts` checks the block condition directly.

**Using the same term as a reader.** The compiler supplies the base
and disjoint incidence switches. A trusted checksum can tie several
of their activation bits by relative XORs. First adjust the base to
the tag reference, then replace each tied group by the union of its
switch supports. The same cycle test now checks the tag on raw
incidences. Disjointness makes the new Gram entries sums of the old
ones. See [CCVII](circular-checksums.md#what-the-equation-sees) for
the term and [CCVIII](alternative-faults.md#two-counts-can-settle-a-hamming-tie)
for a decoder that selects a root.

## Time and space

Let $p$ count active parents, $j$ children, $m$ eligible incidences and $f$ free incidences. Use word-sized indices and expected constant-time dictionary and set access. Assume each selection is presented without redundant repetitions.

| Stage | Time bound |
|---|---|
| Validate and contract | $O(1+p+j+m)$ |
| Components and arc counts | $O(1+p+m-j)$ |
| Switches or a witness, including full rows | $O(1+p+j+m)$ |
| Direct membership | $O(1+m)$ |
| Build ordinary constants with a balanced sum | $O(1+m+f\log(2+f))$ |
| Evaluate the sparse term | $O(1+m+f^2)$ |
| Evaluate the full CCIV term | $O(1+m^2)$ |

There are $m-j$ labelled arcs. At most one breadth-first search is needed. In step 2 charge completed lifts to distinct incidences up to the first collision, plus at most one final simple cycle. The graph and compiled blocks require linear space. Printing the exception can additionally take $O((1+j)\log(2+N))$ characters. Listing every root would incur its own output cost.

The eager category backend copies intermediate unions. Grouping labels in a single frame scan and summing arrows by pairs bounds these copies by the number of free labels per level. Retained subexpressions take at most the corresponding construction and evaluation bounds in space. On an accepted sieve $f\le 2p$, $p^2\le N$ and $m\ge\lfloor N/2\rfloor-1$ from the even composites alone. Thus both constructing and evaluating the sparse equation take linear time and space in the input size. General eligibility maps need not satisfy this estimate.

Starting from $N$, sieve primes through $\lfloor\sqrt N\rfloor$. For each active prime $q$, emit its multiples starting at $2q$, including those below $q^2$. The exact incidence count is

```math
m=\sum_{q\le\sqrt N,\ q\ \mathrm{prime}}(\lfloor N/q\rfloor-1).
```

This costs $O(1+\sqrt N\log\log(3+N)+m)$ time and $O(1+\sqrt N+m)$ space. The usual prime reciprocal sum estimate gives $m=\Theta(N\log\log N)$ asymptotically. This includes generating eligibility, compiling and evaluating once in sparse mode with a supplied base.

## Finite checks and measurements

The unchanged [independent replay](../paper/category-equations/root_replay.py) lists assignments by margins and checks majority closure. Its cycle search also explores simple paths from every child. Even with the least-prime base and no cycles, the product children allow an increasing path for every subset of at least two primes. This is exponential in the number of active primes. The earlier compiler could additionally intersect up to $\binom h2$ pairs for $h$ cycles.

The [differential checks](../paper/category-equations/check_components.py) compared all 22,964 bases on 2,924 labelled graphs through three parents and four children. Among 14,844 fibres, 12,764 were majority-closed. All 15,432 accepted bases reproduced the replay's lifts and complete fibres. All 7,532 rejected bases yielded three members and a missing majority. These are finite checks.

The prime test also agreed on all 1,125 bases for cutoffs 2 through 30. At 12 both term modes were evaluated on all 256 selections for each of four bases. At 169 each of the four bases was checked against all four roots and every one-bit change from that base. A separate smoke test at 10,000 checks a singleton fibre and a rejection.

One CPython 3.12.16 run gave the following median milliseconds per call. The [timing script](../paper/category-equations/time_components.py) uses prepared graphs, five batches and no timing assertions. It compares cycle search plus pair testing with compilation through the program or exception. It excludes eligibility generation and category term construction and evaluation. The examples at 12, 18 and 169 are those above. Larger cutoffs use the least-prime base.

| Cutoff | Incidences | Search and pairs (ms) | Compiler (ms) |
|---:|---:|---:|---:|
| 12 | 8 | 0.0126 | 0.0104 |
| 18 | 13 | 0.0279 | 0.0185 |
| 169 | 219 | 7.6480 | 0.1048 |
| 289 | 396 | 48.9619 | 0.1387 |
| 361 | 514 | 160.3157 | 0.2393 |
| 529 | 780 | 1142.3778 | 0.3011 |

Run from the root of the installed project.

```bash
python -m doctest doc/component-roots.md
python -I -S -B paper/category-equations/root_replay.py
python paper/category-equations/check_components.py
python paper/category-equations/time_components.py
lake build LatticeFiltration.ComponentRoots
```

[Next chapter · CCVI — Finite-list recovery from a tied sieve root](tied-roots.md) uses the exact frame length to recover a missing cutoff and the switch lattice to correct damaged incidence words.
