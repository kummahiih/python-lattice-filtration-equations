# CXCVIII — What are the roots of (X − A) * (X − B)?

[Try a question](../research/questions.md#can-you-choose-the-roots) · [Python](../src/lattice_filtration_equations/discard_roots.py) · [Word cuts](../src/lattice_filtration_equations/word_cuts.py) · [Tests](../tests/test_discard_roots.py) · [Prior chapter](word-origins.md)

Pick some labels. Call the selection X. Can we write a category
equation that gives an empty graph for exactly the choices we want?

Start with two acceptable choices, A and B. Try the expression
`(X - A) * (X - B)`. Each subtraction leaves a list of exceptions.
Multiplication draws an arrow from every exception on the first list
to every exception on the second.

**A single arrow tells us why both choices failed.**

## Try it with three labels

```pycon
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> from lattice_filtration_equations.semantics import context_equal
>>> from lattice_filtration_equations.discard_roots import (
...     raw_product, seal, meet, delta, two_roots, tagged_test,
...     missing_arrows, compile_roots, ForcedRoot, probe_sets, from_probes)
>>> f = Frame("abc")
>>> C, Z = f.C, f.C()
>>> A, B, D = C("a"), C("b"), C("c")
>>> def arrows(t):
...     return sorted(f.state(t).edges)
>>> X = A + B
>>> arrows((X-A)*(X-B))
[('b', 'a')]

```

The b rules out A. The a rules out B. The equation connects the two
witnesses. If the selection is just c, that one label rules out both.
It produces a loop.

```pycon
>>> arrows(raw_product(f, D, A, B))
[('c', 'c')]

```

### Two meanings of zero

A term also has ports where another term can connect. In the Python
library the left ports are called `sinks` and the right ports `sources`.
Even an expression with no arrows can have open ports.

```pycon
>>> t = (A-A)*(A-B)
>>> arrows(t), sorted(t.sources), context_equal(t, Z)
([], ['a'], False)
>>> arrows(t*D)
[('a', 'c')]
>>> context_equal(Z*t*Z, Z)
True

```

Here `Z = C()` is an ordinary empty term. Putting it on both ends
closes the ports and keeps all existing arrows. We call this operation
`seal`. Use `context_equal` with `Z` when the expression will be reused.
The library gives the literal `O` its own multiplication rules.

A **flat** term such as `C("a", "b")` has the same selection on both
sides and no arrows. For flat X, A and B the rules are exact.

| Test | Choices that pass |
| --- | --- |
| The product has no arrows | X is contained in A or in B |
| The product has no arrows and no open ports | X is contained in both |
| The product has no arrows and X is as large as possible under inclusion | A and B, dropping any choice strictly contained in the other |

The first rule follows because a rectangle has no entries when either
side is empty. The second follows because both outside boundaries must
also be empty. This explains why the empty selection passes both tests.

## How to get exactly two roots

One subtraction checks only for extra labels. Reverse the subtraction
to check for missing labels too. Combine the two lists.

```pycon
>>> def difference(x, a):
...     return (x-a) + (a-x)
>>> def either(x):
...     return Z * (difference(x, A) * difference(x, B)) * Z
>>> [context_equal(either(x), Z) for x in (Z, A, B, A+B, D)]
[False, True, True, False, False]
>>> context_equal(either(D), two_roots(f, D, A, B))
True

```

The two lists together form the symmetric difference $X\triangle A$.
The sealed product vanishes exactly at A or B, even when the choices
overlap. Equal choices give one root. The number of arrows is

```math
\lvert X\triangle A\rvert\cdot\lvert X\triangle B\rvert.
```

Each wrong answer gives a rectangle whose sides measure the two
distances. For X equal to the single label c, both distances are two.

### A lattice reading

Use the full label frame and the library's unit regularizer. Let $u$
mark the rows in the first difference with ones, and let $k$ count the
labels in the second difference. Each marked row has the same $k$
neighbours. Every other row is empty. The incidence Gram is therefore

```math
G=I+k uu^{\mathsf T},\qquad
\det G=1+k\sum_i u_i^2.
```

Only the direction of $u$ changes its squared length factor. This gives
the determinant formula, including $u=0$ by direct substitution.
**The determinant is one plus the arrow count.** The identity matrix
here is the regularizer.

```pycon
>>> from lattice_filtration_equations.graph_completion import framed_gram
>>> from lattice_filtration_equations.transformations import Lattice
>>> g = framed_gram(either(D), f.labels, f.labels)
>>> g
((3, 0, 2), (0, 1, 0), (2, 0, 3))
>>> Lattice("exceptions", g).det_squared
Fraction(5, 1)

```

## Can we find the roots just by counting arrows?

Someone hides A and B. We may choose X and ask for the number of
arrows in `two_roots`. We never see their endpoints.

1. Start anywhere. Read the count.
2. Try changing membership of the first label. Keep the change only
   if the count falls. Do this once for each label, stopping at zero.
3. Start again with the complement of the root just found.

**Two passes find both roots in at most $2n+2$ counts on $n$ labels.**
The roots may coincide. The same method works if the observer gives
the Gram determinant, after subtracting one.

Here the hidden answers are ab and bc. We let the observer record
each question and answer so we can follow the calculation.

```pycon
>>> from lattice_filtration_equations.discard_roots import recover_two_roots
>>> history = []
>>> def count(s):
...     value = len(two_roots(f, C(*s), A+B, B+D).operations)
...     history.append(("".join(sorted(s)), value))
...     return value
>>> ["".join(sorted(r)) for r in recover_two_roots(f, count)]
['ab', 'bc']
>>> history
[('', 4), ('a', 3), ('ab', 0), ('c', 3), ('ac', 4), ('bc', 0)]

```

The second pass starts at c. Trying ac raises the count from three
to four. We keep c, try bc and get zero.

### Why one pass reaches a nearest root

A change at a label where both roots agree corrects two errors or
introduces two errors. The test always leaves that label correct.

Where the roots disagree, call the distances to the two roots $p$
and $q$. A flip toward the first changes the count by

```math
(p-1)(q+1)-pq=p-q-1.
```

So the flip helps exactly when the first root is at least as close
as the second. Once one root is closer, every later step keeps it
closer. At an initial tie the first label where the roots differ
chooses a side. Earlier labels agreed with both. Each label needs
only one visit.

The complement of the first answer is as far as possible from it.
Any distinct second root is closer, so the second pass finds it.

**Keep ties unchanged.** Take roots empty and abc. Start at b.
Accepting ties would let us visit ab, a, ac in order. All four
counts are two. Neither root was reached.

**Why the formula matters.** Here is an equation with roots ab and
abc. The count stays at two on the empty selection and all three
singletons. Strict descent from empty gets stuck.

```pycon
>>> def plateau(x):
...     return ((A+B)-x) * (D + meet(x, A+B))
>>> [len(arrows(plateau(x))) for x in (Z, A, B, D, A+B, A+B+D)]
[2, 2, 2, 2, 0, 0]

```

Here we test only for zero arrows. Closing the ports gives the same
counts. The first factor is empty exactly when a and b are present.
The second always contains c.

## Five useful ways to subtract

Use ordinary terms with a single connector and no identity ports.
The examples below use `P` and `Q` for graphs and `X` for a flat selection.

| Goal | Expression | What survives |
| --- | --- | --- |
| Intersect | `P - (P - Q)` | Common arrows and common ports |
| Keep the wiring | `Z * P * Z` | Old arrows with all ports closed |
| Keep the interface | `P - (Z * P * Z)` | Open ports with every old arrow removed |
| See what joining added | `(P * Q) - (P + Q)` | Only previously absent connecting arrows |
| Find missing links | `Z * ((X * X) - (P + loops)) * Z` | Required directed arrows missing from a clique |

Here `loops` supplies one loop at each label. The clique test asks for
both directions between different vertices. A single missing arrow
names a repair.

```pycon
>>> P, Q = A*B, D*A
>>> arrows(P*Q - (P+Q))
[('b', 'c')]
>>> graph = A*B + B*A + A*D
>>> arrows(missing_arrows(f, A+B+D, graph))
[('b', 'c'), ('c', 'a'), ('c', 'b')]
>>> arrows(missing_arrows(f, A+B, graph))
[]

```

### Why keep the old arrows separate?

Let X itself contain an edge. At X equal to P, the first factor
`P-P` is empty. The second factor `P-Q` can still carry an old edge.

```pycon
>>> arrows((P-P)*(P-Q))
[('a', 'b')]

```

Write $S,T,E$ for left ports, right ports and frozen arrows. In the
ordinary fragment the arrows of the raw product are precisely

```math
\big(E_X\setminus(E_A\cap E_B)\big)
\ \cup\
\big((T_X\setminus T_A)\times(S_X\setminus S_B)\big).
```

The first part comes from the two factors. The second part is the new
rectangle. Both must be empty. The surviving outer ports are
$S_X\setminus S_A$ and $T_X\setminus T_B$.

For an exact comparison of **whole graphs**, first make a flat list of
tagged facts. A left port, a right port and an arrow get different
tags. Then apply the two-root test to those lists. This changes the
representation explicitly. A frozen arrow cannot turn into a port by
subtraction alone.

```pycon
>>> marked, answer = tagged_test(f, P, P, Q)
>>> context_equal(answer, marked.C())
True
>>> marked, answer = tagged_test(f, seal(f, P), P, Q)
>>> context_equal(answer, marked.C())
False

```

The last graph has the same arrows as P and different ports. The
Python adapter also labels the shared pass bit of a balanced state.
The raw product theorem above assumes no pass bit.

## Can we prescribe any list of roots?

Here we fix a nonempty finite frame. The unknown X is a flat
selection. We allow fixed ordinary graph constants without identity
ports, parentheses, `+`, `-` and `*`. An expression uses the same
operations on every input. It cannot inspect X and branch in Python.

A third factor is tempting. But three consecutive factors make two
neighbouring rectangles. Even if the first factor is empty, the last
two can still draw arrows.

```pycon
>>> arrows(seal(f, delta(A,A) * delta(A,B) * delta(A,D)))
[('a', 'a'), ('a', 'c'), ('b', 'a'), ('b', 'c')]

```

**The exact rule is a vote.** Pick any three requested roots. Keep a
label if it occurs in at least two of the three. The resulting selection
must also be a root. If this works for every triple, an equation exists.

For example, the three singletons `a`, `b`, `c` vote for the empty
selection. We cannot have just these three roots.

```pycon
>>> try:
...     compile_roots(f, ["a", "b", "c"])
... except ForcedRoot as e:
...     print(len(e.witnesses), sorted(e.forced))
3 []

```

Add the empty selection and a simple equation works. Draw all
arrows in X and remove the loops. An arrow remains exactly when two
different labels were picked.

### Why the vote is necessary

A port at label u depends on just one input bit, whether u belongs to X.
An arrow from u to v depends on at most two bits, membership at u and v.

This holds at X and at every constant. Addition and subtraction
compare the same coordinates. Multiplication keeps the old arrows
and adds an arrow from u to v if the first right port at u and
second left port at v are both open. No third label enters that test.

For any pair of labels, at least two voters agree with the first
winning bit. At least two agree with the second. Among three voters
these groups overlap. So at least one root has exactly the winning
pair of bits. Its arrow was absent, and the vote must also have that
arrow absent. The single-port argument is even simpler.

This proves necessity for both kinds of zero.

### How to build the equation

List which pairs of bits never occur among the requested roots.
Every forbidden pair can produce its own witness arrow. For example,
to require b whenever c is present, emit an arrow when c is present
and b is absent.

```pycon
>>> def violation(x):
...     return seal(f, meet(x,D) * (B-x))
>>> arrows(violation(A+D)), arrows(violation(A+B+D))
([('c', 'b')], [])

```

We can check many such rules at once. Let N be the complement
`C(*f.labels) - X`. The program stores four constant graphs, one
for each row of this table. It groups identical rows of each graph
into complete rectangles, sharing the common suffix.

| Source picked | Target picked | Term to intersect with the forbidden arrows |
| --- | --- | --- |
| no | no | `N * N` |
| no | yes | `N * X` |
| yes | no | `X * N` |
| yes | yes | `X * X` |

Add the four intersections. Closed ports on the constant masks
keep the result closed. A loop can require or forbid one label.
The compiler uses frame order for the direction of a witness, so the
same failed requirement may have a different arrow orientation from
a handwritten test.

```pycon
>>> prefixes = compile_roots(f, ["", "a", "ab", "abc"])
>>> arrows(prefixes(A+B)), arrows(prefixes(A+D))
([], [('b', 'c')])
>>> context_equal(prefixes(Z), Z)
True

```

**Why this suffices.** Suppose a candidate passes every one-bit and
two-bit test. On each pair it agrees with some requested root. We can
extend this statement to any number of labels by induction. From a
set of at least three labels pick three different ones. Omit each
in turn. By induction there is a requested root matching the candidate
on the remaining labels in each case. Their majority matches every
label of the set. By assumption this vote also belongs to the family.
Taking the whole frame proves the claim. An empty family forbids
both values of every label.

This is the classical majority characterization of Boolean relations
defined by clauses of at most two literals. The [reading notes](../neighbors.md#subtraction-and-selection-roots)
separate that result from the translation to category terms.

## Can we recover the equation from a few inputs?

Suppose we can see the output ports and arrows, but the expression
itself is hidden. In the same grammar, four masks also recover its
whole graph action. Here the masks record **present** arrows for each
pair of input bits. Two extra port masks record how each boundary
responds when its label is absent or present.

For eight labels the following six inputs suffice.

```pycon
>>> eight = Frame("abcdefgh")
>>> probes = list(probe_sets(eight))
>>> ["".join(sorted(s)) for s in probes]
['abcdefgh', 'abcd', 'aefg', 'beh', 'cfh', 'dg']
>>> V = eight.C
>>> def hidden(x):
...     return (x - V("a")) * (x - V("b")) + V("c") * V("d")
>>> samples = [(s, hidden(V(*s))) for s in probes]
>>> recovered = from_probes(eight, samples)
>>> from itertools import combinations
>>> all(context_equal(recovered(V(*s)), hidden(V(*s)))
...     for n in range(9) for s in combinations(eight.labels, n))
True

```

Look at any two columns of the selection table. For example, a and b
are both present in the first row. The third row has a alone of the
two. The fourth has b alone. The fifth has neither. We have seen
every possible input for the arrow from a to b.

**How the inputs are chosen.** With $r$ rows, put every label in the
first row. Give each label a different set of $\lfloor r/2\rfloor-1$
further rows. Equal set sizes ensure that both mixed answers occur.
The shared first row gives two yes answers. Two columns together
cover at most $2\lfloor r/2\rfloor-1$ rows, leaving a row for two no
answers. For one label just use both values.

This is a binary covering array. For two or more labels the classical
bound gives at most

```math
\binom{r-1}{\lfloor r/2\rfloor-1}
```

labels on $r\ge4$ rows. The example uses the smallest sufficient row
count. For 32 labels it takes eight probes.

**Why every pair matters.** If a particular combination is never
tested, an expression can emit one arrow only on that combination.
It would look identical to the empty expression in all the tests.
Even a strategy that picks its next probe from previous answers must
cover all pairs on the all-empty answer path to handle every expression.

The conclusion concerns graph behaviour on the frame. Many different
formulas produce the same behaviour. The probe count assumes we see
the **entire** result each time. Just seeing whether it was empty
would give less information. The code checks consistency of the
observations. It cannot verify the grammar of an unknown process
from those observations alone.

## Return to the hidden letters

The [previous chapter](word-origins.md) found two words with
identical two-observer probability tables for either hidden letter.

```pycon
>>> from lattice_filtration_equations.word_origins import experiment
>>> from lattice_filtration_equations.word_cuts import (
...     cut_term, cut_count, run_blocks, gap_counts, reconstruct)
>>> u, v = "abbaaab", "baaabba"
>>> all(experiment(u, t).reports == experiment(v, t).reports for t in "ab")
True

```

Give the observer one new ability. They can choose a subset X of
the a’s by counting just the a’s from the left. The absolute word
positions stay hidden.

Each b splits the a’s into a left set L and a right set R. Apply
the original product `(X-L)*(X-R)`. It draws arrows from selected
a’s on the right to selected a’s on the left. Every arrow marks one
`aba` with this b in the middle.

Before forming the terms, label each endpoint with the rank of the b
as well as the rank of the a. This is an explicit change of labels. Otherwise two b’s can give the same arrow and addition will
keep it only once. The observer only receives the count.

```pycon
>>> cut_count("abba"), len(cut_term("abba", tagged=False).operations)
(2, 1)
>>> cut_count(u), cut_count(v)
(6, 6)
>>> cut_count(u) == experiment(u).filtration().gram[0][1]
True

```

With all a’s selected we recover the mixed Gram entry of the
probability root lattice. Its value alone still cannot separate
the two words.

### Zero arrows reveal runs

A selection has no arrows if and only if no b lies between two
selected a’s. Every nonempty root lies inside one uninterrupted run
of a’s. The maximal roots under inclusion are exactly those runs.

If the runs have lengths $d_i$, each gives $2^{d_i}-1$ nonempty
roots. Count the empty selection once. This gives
$1+\sum_i(2^{d_i}-1)$ roots in total. The code counts ranks from zero.

```pycon
>>> run_blocks(u), run_blocks(v)
(((0,), (1, 2, 3)), ((0, 1, 2), (3,)))
>>> cut_count(u, (0, 1)), cut_count(v, (0, 1))
(2, 0)

```

### Arrow counts recover the gaps

Choose the first two a’s. The number of arrows gives the number of
b’s between them. Repeat with the next pair of consecutive a’s.

```pycon
>>> gap_counts(u), gap_counts(v)
((2, 0, 0), (0, 0, 2))
>>> reconstruct(4, 3, 6, (2, 0, 0)), reconstruct(4, 3, 6, (0, 0, 2))
('abbaaab', 'baaabba')

```

Here is why this recovers any binary word with both letters. Suppose
we know the letter totals $A,B$ and the ordinary pair count $[ab]$
from the previous experiment. Let $g_i$ count b’s in the gap after
the first $i$ a’s, counting the two outer gaps too. Each such b
contributes $i$ pairs to $[ab]$. The $A-1$ probes have supplied
the internal gaps. Solve for the last and first gaps.

```math
g_A=\frac{[ab]-\sum_{i=1}^{A-1} i g_i}{A},
\qquad
g_0=B-\sum_{i=1}^{A}g_i.
```

All gaps must be nonnegative integers. Write the gaps in order,
putting one a between adjacent gaps. This gives the unique word.

**A limit.** The added pair count matters. In `baa` and `aab` every
selection creates zero arrows. Moving a b from one outer gap to the
other is invisible to every cut, yet changes $[ab]$.

## What was checked

- [DiscardRoots.lean](../lean/LatticeFiltration/DiscardRoots.lean)
  proves the product criteria, closing the ports, the two exact flat
  roots and the tagged comparison for ordinary graph triples. It also
  checks the arithmetic for both types of label flip.
- [LocalExpressions.lean](../lean/LatticeFiltration/LocalExpressions.lean)
  proves the endpoint rule and the necessary majority rule for empty
  arrows and for empty graphs. Both files model the rules directly.
- [Equation tests](../tests/test_discard_roots.py) cover all 512 ordered
  triples of selections on three labels, including recovery from every
  starting point. Of the 256 possible root lists
  on those labels, 166 are representable. The tests compare the compiler
  with repeated voting and check the whole output of an eight-label
  example on all 256 inputs.
- [Word tests](../tests/test_word_cuts.py) enumerate 960 combinations
  of a word and a selection through word length six. They check the
  actual arrows, maximal roots, root counts, Gram entry and reconstruction.

The converse by voting, the two-pass argument, the probe bound,
the determinant and the word arguments are written mathematics. The examples materialize their graphs.
Checking triples of requested roots is intended for small explicit
lists. The probe count describes observations, not runtime.

```bash
python -m lattice_filtration_equations.discard_roots
python -m lattice_filtration_equations.word_cuts
python -m doctest doc/discard-roots.md
python -m unittest discover -s tests -p test_discard_roots.py
python -m unittest discover -s tests -p test_word_cuts.py
lake build LatticeFiltration.DiscardRoots LatticeFiltration.LocalExpressions
```

[Next questions](../research/questions.md) · [Categorical foundations](examples/categorical-foundations.md)
