# CCIII — Can the possible counts be roots of a category equation?

[Try the question](../research/questions.md#can-the-possible-counts-be-roots-of-a-category-equation) · [Previous chapter](rounded-roots.md) · [Python](../src/lattice_filtration_equations/count_equations.py) · [Tests](../tests/test_count_equations.py) · [Lean](../lean/LatticeFiltration/CountEquations.lean)

Both displays say **0.04**. The two axes enter together. With at most
50 outcomes, [twelve bags](rounded-roots.md) survive, but the counts
are either **(1, 1)** or **(2, 2)**. Can we write one equation that
accepts those two answers and rejects everything else?

Give each label two boxes. Tick box $a_k$ if a occurs at least $k$
times. The same rule applies to b. Read the boxes in pairs.

| Selection | a₁ | a₂ | b₁ | b₂ | Counts | Result |
| --- | :---: | :---: | :---: | :---: | --- | --- |
| A | ✓ | | ✓ | | (1, 1) | Root |
| X | ✓ | ✓ | ✓ | | (2, 1) | One arrow, a₂ → b₂ |
| B | ✓ | ✓ | ✓ | ✓ | (2, 2) | Root |

**Yes.** For these boxes, the old two-root equation works exactly.
With more labels the answer depends on how we record a count.
We will see where the boxes fail and how a word always works.

## One arrow rules out the middle row

Use the [subtraction chapter](discard-roots.md#how-to-get-exactly-two-roots)
on a new frame of boxes. X, A and B are flat selections on one
connector. Z is the ordinary empty term. All equalities of terms
here test arrows **and** ports.

The raw product `(X-A)*(X-B)` draws no arrows whenever X is
contained in B. Here B contains every box. Closing the raw product
would accept everything. Instead check both missing and extra boxes.

```math
D(X,A)=(X-A)+(A-X),\qquad
Z * \bigl(D(X,A)*D(X,B)\bigr) * Z = Z.
```

The middle row has one extra box relative to A and lacks one box
relative to B. The product draws the arrow between them. In general
the arrows form the rectangle of the two differences. Closing the
ports preserves that rectangle. It is empty exactly at A or B.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> from lattice_filtration_equations.rounded_roots import recover_rounded
>>> from lattice_filtration_equations.count_equations import count_equation
>>> from lattice_filtration_equations.discard_roots import ForcedRoot
>>> from lattice_filtration_equations.semantics import context_equal
>>> f = Frame("ab")
>>> args = f, ("", "ab"), (F("0.04"),) * 2
>>> rows = list(recover_rounded(*args, max_population=50))
>>> len(rows), sorted({r.counts for r in rows})
(12, [(1, 1), (2, 2)])
>>> eq = count_equation(f, rows)
>>> a = (("a", 1), ("b", 1))
>>> b = eq.frame.labels
>>> C, Z = eq.frame.C, eq.frame.C()
>>> A, B, X = C(*a), C(*b), C(*a, ("a", 2))
>>> sorted(eq.frame.state((X-A)*(X-B)).edges)
[]
>>> sorted(eq.frame.state(eq(X)).edges)
[(('a', 2), ('b', 2))]
>>> [context_equal(eq(t), Z) for t in (A, X, B)]
[True, False, True]
>>> eq.decode(a), eq.decode(b)
((1, 1), (2, 2))

```

The compiler takes the **distinct count vectors** in the original
frame order. Each vector determines a diagonal Gram. Populations
that differ only in unused outcomes give the same root. Keep `rows`
to recover those populations too. One measured quotient narrows the
equation to a single root.

```pycon
>>> known = recover_rounded(*args, max_population=50, quotient=("a", 9))
>>> one = count_equation(f, known)
>>> [context_equal(one(one.frame.C(*s)), one.frame.C()) for s in (a, b)]
[False, True]

```

## When do the boxes work?

Use one box $(v,k)$ for each positive threshold through the largest
observed count for label v. Keep at least one per label, even for
zero counts. Leave every box for v empty to record zero. The
encoding is injective. A root must tick an initial segment in every
row, so a tick at two without a tick at one cannot slip through.

**Criterion.** An ordinary equation on these boxes exists exactly
when the count vectors are closed under taking the median in each
coordinate. Use flat X, fixed ordinary constants without identity
ports, and only addition, subtraction and multiplication.

Indeed at least two of three counts reach $k$ exactly when their
median reaches $k$. The majority of three selections therefore encodes
the coordinatewise median. Apply the [majority theorem](discard-roots.md#can-we-prescribe-any-list-of-roots).
For necessity, each output arrow can inspect only its two endpoint
bits. For sufficiency, `compile_roots` makes a witness arrow for
each forbidden pair of bits. It also checks single boxes with loops.
For two vectors `count_equation` uses the rectangle above directly.


## Why two entry blocks always work

The number of possible vectors can be large. **Two marked entry
blocks suffice for the direct encoding**, regardless of their widths.
The proof also covers one block, a measured block count and either
rule for unused outcomes.

One fact drives the proof. A linear inequality in at most two
variables survives coordinatewise medians of three solutions.
For each term, at least two of the three inputs give a contribution
at least as large as the median contribution. The two groups overlap.
One input therefore has a sum at least as large as the sum at the
medians. This proves the fact for an upper bound, even a strict one.
Negate the terms to handle lower bounds.

Take three feasible bags. Let $x_i$ be the median count in block i,
$m$ the median population and $r_i$ the block width. Write
$B=\sum_i r_i x_i$ for the number of labelled outcomes. With cap $N$
and grid readings $t_i/S$, the separate tests

```math
1\le m\le N,\qquad
(2t_i-1)m\le 2Sx_i\lt (2t_i+1)m
```

survive by the fact above, as do the strict order and any fixed
block count. The difficulty is that $B\le m$ could involve three
variables. We are free to choose a different population.

- **Exact fill.** In each bag replace its population by its own
  labelled total in all the tests. Each resulting inequality uses
  at most two counts. They all survive, so choose $M=B$.
- **Unused outcomes allowed.** In each bag its labelled total is at
  most $N$. The lower rounding inequality also holds at that total,
  since decreasing the population helps when $t_i\ge 1$ and the
  inequality is automatic for $t_i=0$. These inequalities in at most
  two counts survive too. Choose $M=\max(m,B)$. The lower test holds
  at both choices. The strict upper test holds at $m$ and stays true
  as the population increases.

Thus the median counts have a witness population. This proves the
criterion for every complete bounded search with at most two blocks.

## Three blocks can force an extra root

Let a enter before b and b before c. Round to the nearest whole unit.
The display reads 0, 0, 1. Take at most eight outcomes. All three of
these bags use exactly eight.

| Bag | a | b | c | Total |
| --- | ---: | ---: | ---: | ---: |
| First | 0 | 3 | 5 | 8 |
| Second | 1 | 2 | 5 | 8 |
| Third | 1 | 3 | 4 | 8 |
| **Median** | **1** | **3** | **5** | **9** |

The third bag uses the tie $4/8$ rounded up. Any ordinary equation
accepting the three box selections also accepts the last row.
That row needs nine outcomes. Even allowing unused outcomes cannot
save it.

```pycon
>>> g = Frame("abc")
>>> stages = ("", "a", "ab", "abc")
>>> bags = list(recover_rounded(g, stages, (0, 0, 1), max_population=8,
...                             scale=1, exhaustive=True))
>>> def read_boxes(boxes):
...     return tuple(sum(u == v for u, k in boxes) for v in g.labels)
>>> try:
...     count_equation(g, bags)
... except ForcedRoot as error:
...     print(sorted(map(read_boxes, error.witnesses)))
...     print("Forced", read_boxes(error.forced))
[(0, 3, 5), (1, 2, 5), (1, 3, 4)]
Forced (1, 3, 5)

```

The obstruction persists with distinct positive readings and no
halfway cases. At a cap of 100, take (10, 30, 60), (11, 29, 60)
and (11, 30, 59), each out of 100. To tenths they all give
(0.1, 0.3, 0.6). Their median (11, 30, 60) needs 101 outcomes.


## A word that always works

Change what one tick means. Sort the distinct vectors in frame order
lexicographically as $c_0,\ldots,c_n$. Write the word `1 2 ... n`.
Step i carries the signed change $d_i=c_i-c_{i-1}$.

Start with $c_0$. Selecting a step means adding its change.
Which selections are safe? Let H be the closed path of consecutive
arrows in this word and U the full selection. Use the
[word equation](filtration-words.md#1-why-a-cut-is-a-root).

```math
P=(U-X)*X,\qquad P-(P-H)=Z.
```

An arrow survives when a selected step lacks its immediate predecessor.
So the roots are exactly the prefixes, including the empty one. At
the cut after step j, successive changes cancel.

```math
c_0+\sum_{i=1}^{j}d_i=c_j.
```

Every vector occurs, exactly once. The empty prefix gives the first
vector even when it contains positive counts. Here step six increases
b by one and decreases c by four. Trying step two alone exposes a
missing prerequisite.

```pycon
>>> steps = count_equation(g, bags, encoding="steps")
>>> steps.decode(()), steps.decode(range(1, 6)), steps.decode(range(1, 7))
((0, 1, 2), (0, 1, 7), (0, 2, 3))
>>> T = steps.frame.C
>>> sorted(steps.frame.state(steps(T(2))).edges)
[(1, 2)]
>>> vectors = sorted({r.counts for r in bags})
>>> len(vectors), len(steps.frame.labels)
(16, 15)
>>> [steps.decode(range(1, j + 1)) for j in range(16)] == vectors
True

```

For one vector we use a spare label and allow only the empty
selection. With no vectors we forbid both states of that label.
This distinguishes an impossible observation from a possible
all-zero count vector.

## What the equation buys us

The threshold equation answers questions about **individual counts**.
A surviving arrow points at one or two incompatible box choices.
The word equation answers questions about **successive changes**.
Its arrows enforce order. Different tables of the same size share the
same path, so keep the initial counts and the changes to interpret it.

Both methods first enumerate and deduplicate the possible counts.
They are intended for small finite examples. The threshold compiler
can inspect every triple of vectors. The step code needs one fewer
step than vectors when there are at least two. Evaluating either term
uses fixed category operations on the new frame. The arithmetic
interpretation belongs to the decoder.

[Tests](../tests/test_count_equations.py) compare all flat selections
on small frames with the intended roots and check the sixteen cuts
above. [Lean](../lean/README.md#cciii--can-the-possible-counts-be-roots-of-a-category-equation)
proves the eight-outcome obstruction and that the decoded cuts give
exactly the rows of a supplied nonempty table. The two-block proof
above is a separate argument.

```bash
python -m lattice_filtration_equations.count_equations
python -m doctest doc/count-equations.md
python -m unittest discover -s tests -p test_count_equations.py -v
lake build LatticeFiltration.CountEquations
```

[Next question](../research/questions.md#can-we-build-the-equation-before-listing-the-counts) · [Example index](examples/categorical-foundations.md#subtraction-and-roots)
