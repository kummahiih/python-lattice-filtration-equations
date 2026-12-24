# CCX — Which tensor stages do the factor filters predict?

[Python](../src/lattice_filtration_equations/tensor_filters.py) · [Tests](../tests/test_tensor_filters.py) · [Lean](../lean/LatticeFiltration/TensorFilters.lean) · [Example index](examples/categorical-foundations.md#subtraction-and-roots)

Take two orthogonal lattices. In each, the first axis enters the
canonical filtration before the second. In their tensor product, which
enters first, $e_1\otimes f_2$ or $e_2\otimes f_1$?

**Either can enter first. They can also tie.** The factor filters give
an equation for all possible individual stages. A whole filtration
has to pass a further test because every stage uses the same two metrics.

## Switch the middle two axes

Write $ij$ for the marked tensor axis $e_i\otimes f_j$. Use the Gram
diagonals $(1,4)$ and $(1,t)$ with $t\gt 1$. By the
[ordinary tensor rule](tensor-geometry.md#1-ordinary-euclidean-tensors)
the squared lengths in row order are $1,t,4,4t$.
On a diagonal lattice the canonical filter admits axes in order of
squared length and admits a tie as a single block.

| $t$ | Order of the four axes | Stage of rank two | Squared covolume of the quotient after rank one |
| ---: | --- | --- | ---: |
| 2 | 11, 12, 21, 22 | 11 and 12 | 2 |
| 4 | 11, then 12 and 21 together, then 22 | None | 16 |
| 8 | 11, 21, 12, 22 | 11 and 21 | 4 |

For $t=4$ the middle quotient has rank two and Gram diagonal $(4,4)$.
Its squared covolume is $4\cdot4$. This is where the rank-two stage went.

```pycon
>>> from lattice_filtration_equations.tensor_filters import tensor_filter
>>> from lattice_filtration_equations.semantics import context_equal
>>> tie = tensor_filter((1, 4), (1, 4))
>>> frame = tie.metric.frame
>>> low, high = (tensor_filter((1, 4), (1, t), frame=frame) for t in (2, 8))
>>> for f in (low, tie, high):
...     print(f.metric.ranks, sorted(frame.state(f.metric.term - f.grid).edges))
(0, 1, 2, 3, 4) [((1, 2), (2, 1))]
(0, 1, 3, 4) [((1, 2), (2, 1)), ((2, 1), (1, 2))]
(0, 1, 2, 3, 4) [((2, 1), (1, 2))]
>>> tie.metric.equations.chain, tie.metric.equations.stages["L2"].quotient_det_squared
(C(L0) * C(L1) * C(L2) * C(L3), Fraction(16, 1))

```

The subtraction shows the comparisons supplied by the metric beyond
the factor filters. All three examples share a frame so the labels
and connector agree. The two strict orders even have the same ranks.
Their different rank-two sublattices are visible in the arrows.

## An equation for one stage

Use positive integer squared lengths $a_i,b_j$. As in
[CXCIX](filter-arrows.md), an arrow points from a prerequisite to the
axis that needs it. On pairs of labels form two closed graphs.

| Graph | When $(i,j)$ points to $(k,l)$ | Information used |
| --- | --- | --- |
| $P$ (`grid`) | $a_i\le a_k$ and $b_j\le b_l$ | Two marked factor filters |
| $H$ (`metric.term`) | $a_i b_j\le a_k b_l$ | The tensor Gram |

To build $P$, let $F_r$ and $G_s$ be the two factor stages as sets of
labels. Write $B_r$ and $D_s$ for the labels newly admitted at each step.
For each block pair add the rectangle of arrows

```math
(F_r\times G_s)\longrightarrow(B_r\times D_s).
```

The program forms pairs of labels first. It then uses
`C(*sources) * C(*targets)` to draw a rectangle, `+` to unite the rectangles and
`seal` to close the two outer ports. Graph multiplication here connects
ports. The Euclidean tensor product separately multiplies Gram entries.

Let $U$ be the full set of pairs and let $X$ be a flat selection. Form
the ordinary term `Q = (C(*U) - C(*X)) * C(*X)`. Solve

```math
W_P(X)=Q-(Q-P)=C().
```

The left side retains precisely the arrows of $P$ from an omitted
label to a chosen one. Closing $P$ also closes this intersection, so
we can test equality to the ordinary empty term including its ports.
Replacing $P$ by $H$ tests membership in the actual filtration.

```pycon
>>> row = {(1, 1), (1, 2)}
>>> context_equal(tie.violations(row), frame.C())
True
>>> sorted(frame.state(tie.metric.violations(row)).edges)
[((2, 1), (1, 2))]
>>> [row in f.metric.prefixes for f in (low, tie, high)]
[True, False, False]
>>> from lattice_filtration_equations.discard_roots import meet
>>> context_equal(meet(low.metric.term, high.metric.term), tie.grid)
True
>>> context_equal(low.metric.term + high.metric.term, tie.metric.term)
True

```

The last two identities describe this particular crossing. In general
$P$ is contained in $H$ by multiplication of positive inequalities.
Every metric stage therefore solves the factor equation.

## Every root can be realized separately

Fix the two **marked** factor filtrations and allow their squared
lengths to vary. Contract tied axes in each factor. Suppose this leaves
$n$ row blocks and $m$ column blocks, in increasing order.

**The roots are exactly the possible canonical tensor stages.** This
includes zero and the whole lattice. Each selection denotes the integral
span of its axes, a saturated coordinate sublattice.

1. Inside a block pair the arrows go both ways, so a root takes the
   entire block pair or none of it. Closing under earlier columns
   selects a prefix in each row. Closing under earlier rows makes
   the widths $m\ge k_1\ge\cdots\ge k_n\ge0$. Conversely these two
   conditions satisfy every arrow, since we can decrease one coordinate
   at a time. There are $\binom{n+m}{n}$ such staircases, by choosing
   the positions of the $n$ downward steps of their boundary path.
2. Number the blocks from one. Put $s=n+1$ and assign every axis in
   row block $i$ or column block $j$ the respective squared length

```math
a_i=2^{(m-k_i)s+i},\qquad b_j=2^{js}.
```

Both lists strictly increase between blocks. Within each block the
same value is repeated, preserving the original ties. Take the cutoff
$T=2^{ms+n}$. The exponent of $a_i b_j$ is $(m-k_i+j)s+i$.
If $j\le k_i$ it is at most $ms+n$. Otherwise it exceeds $ms+n$
because $s=n+1$. Thus the cutoff selects exactly the proposed stage.

```pycon
>>> a, b, cutoff = tie.realize(row)
>>> a, b, cutoff
((2, 256), (8, 64), 256)
>>> witness = tensor_filter(a, b, frame=frame)
>>> context_equal(witness.grid, tie.grid), row in witness.metric.prefixes
(True, True)
>>> {(i,j) for i,j in frame.labels if a[i-1]*b[j-1] <= cutoff} == row
True

```

### Two metrics recover all the shared arrows

The meet calculation in the opening example works in every grid size.
In fact $P$ is the **intersection of all compatible metric graphs**,
and two of those graphs suffice. On the same numbered blocks take
the following two pairs of Gram diagonals.

| Priority | Row weight | Column weight | Product |
| --- | --- | --- | --- |
| Rows first | $2^{mi}$ | $2^j$ | $2^{mi+j}$ |
| Columns first | $2^i$ | $2^{nj}$ | $2^{i+nj}$ |

In the first graph a single row step outweighs all $m-1$ column
steps. In the second graph a column step outweighs all $n-1$ row
steps. Incomparable cells therefore appear in opposite orders.
All comparable pairs keep their required arrows in both graphs.
Their meet is $P$, and every compatible metric contains $P$.

Taking this meet **before solving** matters. On three rows and three
columns the equation for $P$ has $\binom{6}{3}=20$ roots. Each of the
two metrics gives ten stages including zero, and they share at least
zero and the whole lattice. Simply pooling those stages misses roots.

## Two ties that force a third

Now fix three strictly ordered axes in each factor. A candidate flag
with $r$ nonzero stages uses every **entry time** from 1 through $r$
at least once. Times increase strictly along each row and each column.
Equal times mean simultaneous arrivals.
Consider this proposal.

| Entry time | Column 1 | Column 2 | Column 3 |
| --- | ---: | ---: | ---: |
| Row 1 | 1 | 2 | 3 |
| Row 2 | 2 | 4 | 5 |
| Row 3 | 4 | 5 | 6 |

Every stage passes the factor equation. But $12$ ties $21$, so
$b_2/b_1=a_2/a_1$. Also $23$ ties $32$, so $b_3/b_2=a_3/a_2$.
Multiply to get $b_3/b_1=a_3/a_1$. This forces $13$ and $31$ to
tie. The table puts them at times three and four.

```pycon
>>> from lattice_filtration_equations.tensor_filters import trial_flag, cycle_tests, census
>>> square = tensor_filter((1, 2, 4), (1, 2, 4))
>>> times = (1, 2, 3,  2, 4, 5,  4, 5, 6)
>>> trial = trial_flag(times, frame=square.metric.frame)
>>> trial.ranks
(0, 1, 3, 4, 6, 8, 9)
>>> all(context_equal(square.violations(x), trial.frame.C()) for x in trial.prefixes)
True
>>> cycle_tests(trial), cycle_tests(square.metric)
((False, True), (True, True))

```

`trial_flag` uses the entry times as an auxiliary diagonal to produce
the proposed comparison graph $K$. Its only role is to encode the order.
Request the following three arrows in a closed term $D$ and the three
reversed arrows in $D^{\mathrm{rev}}$.

```math
12\to21,\qquad 23\to32,\qquad 31\to13.
```

`cycle_tests` checks `D - K` and `D_rev - K` for contextual equality
to `C()` and returns the two truth values. **They must agree.**
Indeed, if all three forward comparisons hold, multiplying their
squared lengths uses each row and column once on each side.

```math
(a_1 b_2)(a_2 b_3)(a_3 b_1)=(a_2 b_1)(a_3 b_2)(a_1 b_3).
```

All factors are positive, so even one strict inequality would be
impossible. The same proof applies in reverse. Two true answers mean
three ties. Two false answers mean each direction lacks an arrow.
The program compares the answers outside the term algebra.

## How often does a whole flag work?

For this $3\times3$ problem the two tests agreeing is also **sufficient**.
Here is the complete finite check, including ties between incomparable
cells. We distinguish marked axes throughout.

| Nonzero stages | Candidate flags | Integer witnesses | Excluded |
| ---: | ---: | ---: | ---: |
| 5 | 1 | 1 | 0 |
| 6 | 14 | 6 | 8 |
| 7 | 56 | 32 | 24 |
| 8 | 84 | 64 | 20 |
| 9 | 42 | 36 | 6 |
| **Total** | **197** | **139** | **58** |

* Enumerate the next arrival by taking any nonempty subset of the
  remaining cells whose upper and left neighbours have already entered
  (when present). These are exactly the possible next blocks. Repeating
  this rule visits each candidate once.
* Independently try $(1,2^u,2^{u+v})$ and $(1,2^x,2^{x+y})$ for all
  four gaps from 1 through 5. Sort the nine products, keeping equal
  products together. The 625 trials supply 139 distinct flags.
* The remaining 58 each fail the three-comparison test. This excludes
  **all** positive factor metrics for those flags. The finite range
  supplies witnesses only. It places no bound on a hypothetical solution.

```pycon
>>> flags = census()
>>> len(flags), sum(w is not None for w in flags.values())
(197, 139)
>>> flags[times] is None
True
>>> flags[1, 2, 3,  2, 3, 4,  3, 4, 5]
((1, 2, 4), (1, 2, 4))

```

For the tie-free row, taking logarithms turns the product order into
the order of an outer sum. Mallows and Vanderbei give the same 36 of
42 count and the strict three-comparison obstruction in
[Which Young Tableaux Can Represent an Outer Sum?](https://cs.uwaterloo.ca/journals/JIS/VOL18/Vanderbei/vand3.pdf#page=3).
See also [Araujo et al., Proposition 2.1 and Example 2.2](https://arxiv.org/pdf/2302.09194#page=5)
for the general cancellation argument. Here the weak tests keep ties
intact, as the canonical filtration requires.

For a geometric reading of the strict case, [Black and Sanyal,
Theorem 5](https://arxiv.org/pdf/2207.12221#page=4) pair a rectangular
tableau with two permutations to specify a monotone path on a
permutahedron. The path is coherent exactly when the tableau admits
these additive scores. The 36 realizable strict tableaux count only
the tableau component. The [path comparison](local-to-global.md#two-questions-about-permutation-paths)
explains how the integral swaps in DSP IV differ.

## Reproduce the experiment

```bash
python -m lattice_filtration_equations.tensor_filters
python -m doctest doc/tensor-filters.md
python -m unittest discover -s tests -p test_tensor_filters.py -v
lake build LatticeFiltration.TensorFilters
```

The [tests](../tests/test_tensor_filters.py) independently merge
consecutive ranks of all strict orders, discard mergers that violate
row or column strictness and compare the entire set of flags. They
replay every witness through the tensor Gram and canonical solver.
The [Lean model](../lean/LatticeFiltration/TensorFilters.lean) covers
pair prerequisites, integer products, the exponent construction and
cancellation of integer sums. The enumeration and the connection to
Euclidean lattices are separate arguments.

The code numbers axes from one in their original input order, including
unsorted inputs. The explicit graphs may use quadratically many arrows
in the tensor rank. The default budget is 64 tensor axes. The staircase
argument uses two diagonal factors. The complete flag test is specific
to three distinct levels per factor. For general tensor metrics see
[XCI](tensor-geometry.md), and for maps on restricted domains see
[CXXXI](guarded-transport.md).
