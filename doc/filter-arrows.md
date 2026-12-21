# CXCIX — Which arrows does a lattice filtration give us?

[Python](../src/lattice_filtration_equations/filter_arrows.py) · [Tests](../tests/test_filter_arrows.py) · [Lean](../lean/LatticeFiltration/FilterArrows.lean) · [Try it first](../research/questions.md#which-two-arrows-disappear)

**An arrow points from a prerequisite to the axis that needs it.**
Draw $u\to v$ if $u$ enters the filtration at the same time as $v$
or earlier. Every stage that contains $v$ must contain $u$.
Two opposite arrows mean that the axes enter together.

This is useful for probability roots when we want to know which
quantities are equal or which one is larger. To read their numerical
values we also keep the marked axes, the block lengths and the
normalization of the experiment.

## One picture, two kinds of arrow

Take cutoff 12 and keep only arrivals 5 and 7 in the
[marked sieve experiment](probability-root.md). For one draw, R means
retained and D means deleted. For two independent draws with the same
arrival, R means an even number of deletions and D an odd number.

![Directed comparison graphs for one and two draws. The second graph loses just the arrows from R5 and D5 to R7.](filter-arrows.svg)

[Open the diagram](filter-arrows.svg)

Read the ranks above each panel from left to right. These arrows
represent **strict inclusion of stages**. Read the arrows between
circles as **requirements on axes**. The drawn arrows do not say
where a walker travels.

| Axis | Eligible origins at one draw | Count at one draw | Count at two draws |
| --- | --- | ---: | ---: |
| D₇ | None | 0 | 0 |
| R₇ | 1 | 1 | 1 |
| R₅ | 1 | 1 | 2 |
| D₅ | 10 | 1 | 2 |

At arrival 5 the two equal-status histories are (1,1) and (10,10).
The two mixed histories are (1,10) and (10,1). At arrival 7 only
(1,1) is possible. The diagonal lattice uses one plus each count
as a squared length. The extra one keeps a zero count visible.

For one draw the squared lengths are 1, 2, 2, 2. At rank one we have
only D₇. The three remaining axes enter together. With two draws the
lengths squared are 1, 2, 3, 3. **The pair D₇, R₇ now forms a whole
stage by itself.**

```pycon
>>> from lattice_filtration_equations.filter_arrows import sieve_network, stage_network
>>> from lattice_filtration_equations.semantics import context_equal
>>> one = sieve_network(12, [5, 7])
>>> two = sieve_network(12, [5, 7], draws=2, frame=one.frame)
>>> one.ranks, two.ranks
((0, 1, 4), (0, 1, 2, 4))
>>> one.equations.chain, two.equations.chain
(C(L0) * C(L1) * C(L2), C(L0) * C(L1) * C(L2) * C(L3))
>>> def arrows(t):
...     return sorted(one.frame.state(t).edges)
>>> arrows(one.term - two.term)
[((5, 'D'), (7, 'R')), ((5, 'R'), (7, 'R'))]
>>> arrows(two.term - one.term)
[]

```

The two marked graphs share a frame. The labels refer to the same
arrival and parity across the two experiments. The stage name L2 alone
would refer to rank four on the left and rank two on the right.

## Why subtraction finds exactly the new stage

Try keeping only D₇ and R₇. Look for an arrow from an omitted axis
to an axis we chose. Such an arrow tells us precisely what is missing.

```pycon
>>> pair = {(7, "D"), (7, "R")}
>>> arrows(one.violations(pair))
[((5, 'D'), (7, 'R')), ((5, 'R'), (7, 'R'))]
>>> arrows(two.violations(pair))
[]
>>> context_equal(one.term - two.term, one.violations(pair))
True

```

### How to build the equation

Take a basis adapted to the filtration. Each stage is spanned by an
initial part of that basis. Write $F_j$ for the **set of basis labels**
at stage $j$, starting with the empty set. Let $U$ be the whole set.
The [existing stage graph](../src/lattice_filtration_equations/equations.py)
uses one node per stage. We add a second graph H with one node per
basis label. For every new block $B_j=F_j\setminus F_{j-1}$, add
all arrows from $F_j$ to $B_j$. Close the outer ports with the
ordinary empty term Z.

```python
H = Z
for before, after in zip(prefixes, prefixes[1:]):
    H = H + C(*after) * C(*(after-before))
H = Z * H * Z
```

A block is a clique with both directions and loops. All earlier
blocks point into it. If we contract each clique and remove the loops,
we get the strict inclusion graph on the **nonzero** stages.
The empty stage has no basis label.

For a flat choice X form the product `P = (U-X)*X` using flat terms.
The expression `P-(P-H)` keeps precisely its arrows in H.
Call the result $W_H(X)$. The closed ports of H make this a closed term.

**The roots of this one equation are all the stages.** A stage has
no missing prerequisite. Conversely, in any nonempty choice take a
label that entered last among those chosen. Every label from its stage
or earlier points to it. With zero violations they must all have been
chosen. This gives exactly that stage. The empty choice gives stage zero.

A singleton choice gives the rank of the stage in which its label
entered, minus one. Add one back to recover the ranks from counts alone.

```pycon
>>> labels = [(7, "D"), (7, "R"), (5, "R"), (5, "D")]
>>> [[net.entry_rank(v) for v in labels] for net in (one, two)]
[[1, 4, 4, 4], [1, 2, 4, 4]]

```

### What is the difference of two filters?

Let K be another such graph on the same marked labels with stage sets
$G_j$. There is an exact identity of closed arrow sets.

```math
H\setminus K=\bigcup_j W_H(G_j).
```

An old arrow $u\to v$ disappears exactly when the new filter admits
$v$ before $u$. The stage where $v$ enters witnesses the violation.
Conversely any new stage containing $v$ without $u$ rules out that
arrow in K. This proves both directions, including changes in order.

Consequently K has only arrows of H exactly when every old stage is
still a stage of K. **Splitting a tie removes arrows and adds choices
that satisfy the equation.** In the picture there is just one new
stage, so its two violations account for the entire difference.

## Where the two factors come from

Let consecutive stages A and B have ranks $a$ and $b$. Choose $k$
labels, keeping all of A and staying inside B. Every omitted member
of B and every chosen member outside A are in the same tied block.

```math
W_H(X)=(B\setminus X)\times(X\setminus A),
\qquad
\lvert W_H(X)\rvert=(b-k)(k-a).
```

This is the [two-root product](discard-roots.md) with the upper stage
first. Between the two stages each symmetric difference simplifies
to one subtraction. Both factors were forced by the filtration.

```pycon
>>> from lattice_filtration_equations.discard_roots import two_roots
>>> C = one.frame.C
>>> lo, hi = one.prefixes[1:]
>>> check = two_roots(one.frame, C(*pair), C(*hi), C(*lo))
>>> context_equal(check, one.violations(pair))
True

```

Even if we allow **any** $k$ labels, this is the smallest possible
count for $a\le k\le b$. Every missing label of B points to every
selected label outside A. There are at least $b-k$ of the former
and $k-a$ of the latter. Choosing inside the interval attains the
bound. So the graph alone gives this table.

| Number chosen | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Minimum violations, one draw | 0 | 0 | 2 | 2 | 0 |
| Minimum violations, two draws | 0 | 0 | 0 | 1 | 0 |

For a choice inside the interval the unit-regularized incidence Gram
of the **violation graph** has determinant $1+(b-k)(k-a)$ by the
rectangle calculation in CXCVIII. This is a separate measurement
from the determinant of the original probability lattice.

The guarantee in CXCVIII about finding a root in one pass is specific
to its two-root count. A filter may have many stages. Here is a
[case where a second visit is necessary](../research/failures.md#one-pass-through-a-filter).

## What is left of the probability roots?

At an odd arrival $n$ in the first sieve step let $r$ count retained
origins and $d$ deleted origins. Use $M$ for the degree sum on the
original walk. Two independent walkers both coming from the retained
group to this arrival have joint probability $q_{RR}=(r/M)^2$.
Likewise $q_{DD}=(d/M)^2$. These are unconditional probabilities.
We take nonnegative square roots. The experiment supplies no phase.

The marked Gram has diagonal entries $1+r$ and $1+d$. The first
sieve step has $r=d$ or $r=d+1$, so $D_n\to R_n$ is always present.
**The missing reverse arrow is the scaled difference of the roots.**

```math
\mathbf{1}_{R_n\to D_n\ \mathrm{absent}}
= M\big(\sqrt{q_{RR}}-\sqrt{q_{DD}}\big) = r-d.
```

Ask for one R to D arrow per arrival. Subtract H from that request.
An arrow in the answer is a comparison **missing from H**.

```pycon
>>> arrows(one.excess()), arrows(two.excess())
([((7, 'R'), (7, 'D'))], [((7, 'R'), (7, 'D'))])
>>> one.mass, one.roots(5), one.roots(7)
(46, (Fraction(1, 46), Fraction(1, 46)), (Fraction(1, 46), Fraction(0, 1)))
>>> sieve_network(15, [3]).roots(3)
(Fraction(1, 20), Fraction(1, 30))

```

At cutoff 15 and arrival 3 this is $60(1/20-1/30)=1$.
For general unequal counts a missing reverse arrow gives only the
sign. The exact bit uses the one-extra property of this sieve.

### How to keep the numerical values

The order tells us where to look. In this diagonal model a block of
size $s$ with common squared length $1+h$ has squared quotient
covolume $Q=(1+h)^s$. The program asks the network for the entry
rank of the marked axis, looks up the corresponding quotient and
computes $h=Q^{1/s}-1$ exactly. The nonnegative probability root
is $h/M$ for a single draw.

| At arrival 3 | Directed comparison | Squared length of each axis | M | Both roots |
| --- | --- | ---: | ---: | --- |
| Cutoff 12 | Two ways | 3 | 46 | 1/23 |
| Cutoff 18 | Two ways | 4 | 80 | 3/80 |

```pycon
>>> u = sieve_network(12, [3])
>>> v = sieve_network(18, [3], frame=u.frame)
>>> context_equal(u.term, v.term), u.roots(3), v.roots(3)
(True, (Fraction(1, 23), Fraction(1, 23)), (Fraction(3, 80), Fraction(3, 80)))

```

Even a fully marked order cannot tell those numbers apart. The
quotient formula needs equal orthogonal lengths within each block.
For a general lattice a quotient volume alone does not give individual
generator lengths.

### Why the arrows stop changing after the second draw

Take $t$ independent draws, all required to arrive at the specified
$n$. A draw is one eligible incoming edge. Write $e_t,o_t$ for the
counts of histories with an even or odd number of deletions. The first
counts are $r,d$. A new deletion switches the parity.

```math
e_{t+1}=r e_t+d o_t,\qquad o_{t+1}=d e_t+r o_t.
```

Adding and subtracting these equations gives, for positive $t$,

```math
e_t+o_t=m^t,\qquad e_t-o_t=(r-d)^t=r-d,
\qquad m=r+d=\lfloor N/n\rfloor.
```

The two marks now mean even and odd. The same missing arrow reads
the same bit. For joint events involving two independent copies
of the entire history, the two nonnegative roots are $e_t/M^t$
and $o_t/M^t$.

Compare arrivals with different positive totals $a\lt b$.
At one draw their counts are floors and ceilings of half the total.
An axis from the smaller row can tie an axis from the larger row
but cannot exceed it. From two draws on, $b^t-a^t\ge 3$.
Even rounding the smaller half up and the larger half down leaves
a strict gap. Within a fixed total the parity bit decides all ties.

Thus the second graph can only lose arrows. **Every later graph
has exactly the same marked arrows as the second**, for a fixed set
of arrivals. The equality concerns the order graph. The quotient
volumes and the probabilities keep changing.

```pycon
>>> third = sieve_network(12, [5, 7], draws=3, frame=one.frame)
>>> context_equal(two.term, third.term), two.roots(5) == third.roots(5)
(True, False)

```

This statement uses independent draws, repeated origins, the parity
split, disjoint columns per arrival and the common unit offset.
The first two cases use the explicit [origin graphs](probability-root.md).
For higher powers the program uses their counts and builds the
diagonal Gram without listing every history.

## Two checks on the interpretation

### A comparison arrow and a walk step are different data

Reverse a directed three-cycle. Both adjacency matrices are
permutation matrices. Multiplying either by its transpose gives
the identity. The unit-regularized row Gram is twice the identity
both times. Its filtration cannot tell which way the cycle went.
Keep the original edges when their direction matters.

It also matters which graph we feed back into the Gram calculation.
The tied pair at arrival 3 has four comparison arrows, counting
loops. Its two rows now have identical neighbours. Rebuilding a Gram
from these new arrows produces an extra stage.

```pycon
>>> from lattice_filtration_equations.graph_completion import framed_gram
>>> from lattice_filtration_equations.filtration import canonical_filtration
>>> new_gram = framed_gram(u.term, u.frame.labels, u.frame.labels)
>>> new_gram, u.ranks, stage_network(canonical_filtration(new_gram)).ranks
(((3, 2), (2, 3)), (0, 2), (0, 1, 2))

```

The original axes had disjoint origin columns. The comparison graph
has shared columns. Its new short direction is their difference.

### Word probabilities can need a mixed direction

In the [word experiment](word-origins.md) two observers choose an a
independently around the same hidden b. The two count columns L and R
can overlap. Consider three words with the same disagreement probability.

```pycon
>>> from lattice_filtration_equations.word_origins import experiment
>>> for word in ("ababb", "babab", "bbaba"):
...     e = experiment(word)
...     f = e.filtration()
...     print(word, e.disagreement, stage_network(f.stages).ranks, f.stages[1].basis)
ababb 1/6 (0, 1, 2) ((0, 1),)
babab 1/6 (0, 2) ((1, 0), (0, 1))
bbaba 1/6 (0, 1, 2) ((1, 0),)

```

The first filter takes R first, the second takes both together,
the third takes L first. A fourth example shows why we keep the
basis from the actual filtration.

```pycon
>>> f = experiment("aaabbaba").filtration()
>>> f.gram, f.stages[1].basis
(((34, 16), (16, 9)), ((1, -2),))
>>> marked = stage_network(f.stages)
>>> sorted((x, y) for x, y in marked.edges if x != y)
[((1, -2), (0, 1))]

```

Here the first stage is spanned by $L-2R$. Neither original column
alone names that line. A change of adapted basis can change the
labels of the network. The stages as sublattices are what matters.

## Evidence and limits

- [Lean](../lean/LatticeFiltration/FilterArrows.lean) proves the
  stage test, the rectangle inclusion and equality, the lost-arrow
  identity, the unit-gap comparison, the parity step and the power
  separation inequality for supplied entry numbers and counts.
- [Tests](../tests/test_filter_arrows.py) enumerate 75 ordered partitions
  of four labels and all 5,625 ordered pairs of such filters. They check
  the graph expressions, the minima, named probability roots at cutoffs
  3 through 24 for 1, 2, 3, 4 and 7 draws, and the counterexamples.
- The cardinality and determinant arguments and the full history
  interpretation are written proofs. Stage construction relies on
  the existing canonical filtration solver. The graph compiler only
  checks nesting and names. Explicit comparison graphs can take
  quadratic space. No claim of priority is made.

```bash
python -m lattice_filtration_equations.filter_arrows
python -m doctest doc/filter-arrows.md
python -m unittest discover -s tests -p test_filter_arrows.py -v
lake build LatticeFiltration.FilterArrows
```

[Next chapter](filtration-words.md) Write these two filters as five-letter
words and reconstruct a probability experiment from the solutions.

[What to try next](../research/questions.md#how-much-of-the-metric-must-we-keep) · [Example index](examples/categorical-foundations.md#subtraction-and-roots)
