# CC — A lattice filtration as the solutions of one equation

[Try the puzzle](../research/questions.md#can-one-letter-create-a-stage) · [Previous chapter](filter-arrows.md) · [Python](../src/lattice_filtration_equations/filtration_words.py) · [Tests](../tests/test_filtration_words.py) · [Lean](../lean/LatticeFiltration/FiltrationWords.lean)

Write **abcdb**. Cut it anywhere, provided no letter appears on both
sides. Keep the letters on the left and ignore repetitions.

There are three answers. Take nothing, take a, or take all four letters.
Now change the final b to c. Suddenly we can take a and b together.

![Two five-letter words. Repeating b blocks a cut after ab. Repeating c instead allows it.](filtration-words.svg)

These are the two lattice filtrations from the
[directed sieve example](filter-arrows.md#one-picture-two-kinds-of-arrow).
At cutoff 12 we used arrivals 5 and 7. The letters name the same
four marked axes as in that example. The extra cut gives the new
rank-two stage.

**One word can encode all the distinct stages of a finite filtration**
from zero to the full lattice in a nonempty adapted basis.
Every basis label occurs in the word. Its legal cuts solve one category
equation. From the solutions we can construct a probability experiment
whose lattice has exactly those marked stages. Different experiments
can give the same stages.

## 1. Why a cut is a root

Each letter stands for a singleton term. Multiply them in order.
The word abcdb draws four arrows.

```pycon
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> from lattice_filtration_equations.filtration_words import (
...     read_word, legal_cuts, from_roots, from_graph, experiment)
>>> from lattice_filtration_equations.semantics import context_equal
>>> f = Frame("abcd")
>>> C, Z = f.C, f.C()
>>> H = Z * (C("a") * C("b") * C("c") * C("d") * C("b")) * Z
>>> def arrows(term):
...     return sorted(f.state(term).edges)
>>> arrows(H)
[('a', 'b'), ('b', 'c'), ('c', 'd'), ('d', 'b')]

```

Here Z is the ordinary empty term. It closes the ends of the word.
An arrow from u to v means that selecting v requires u.

Let U contain every label. As in the [previous chapter](filter-arrows.md#how-to-build-the-equation),
test only **flat selections** `X = C(*S)` for subsets S of the frame.
Both ports expose exactly S and X has no arrows. The product P draws
all arrows from missing to selected labels. Two subtractions intersect
those arrows with H.

```pycon
>>> U = C(*f.labels)
>>> def W(X):
...     P = (U-X)*X
...     return P-(P-H)
>>> arrows(W(C("a", "b")))
[('d', 'b')]
>>> [context_equal(W(C(*s)), Z) for s in ("", "a", "ab", "abcd")]
[True, True, False, True]

```

The restriction matters. For `C("a", "c")` the arrow b to c reports
the missing b. The product `C("a") * C("c")` gives an empty result
under W, but it already contains an arrow and has different ports.

```pycon
>>> arrows(W(C("a", "c")))
[('b', 'c')]
>>> context_equal(W(C("a") * C("c")), Z)
True

```

**Solve `W(X) = Z`.** Write 1 under every selected letter and 0
under every other letter. An arrow violates the equation exactly
where a 0 is immediately followed by a 1. For the selection ab the
bits under abcdb are 11001. The last two bits explain the arrow d to b.

Without a 01, all the ones come first. Cut after the last one, or
at the start if there are none. Each occurrence of the same letter
has the same bit. The cut therefore cannot separate two occurrences
of one letter. Conversely every legal cut gives such a bit sequence
and solves the equation.

```pycon
>>> def show(word):
...     return ["".join(sorted(s)) for s in word.stages]
>>> one, two = (read_word(f, w) for w in ("abcdb", "abcdc"))
>>> one.cuts, show(one)
((0, 1, 5), ['', 'a', 'abcd'])
>>> two.cuts, show(two)
((0, 1, 2, 5), ['', 'a', 'ab', 'abcd'])
>>> context_equal(H, one.term)
True

```

The last cut is at position five. Its rank is four because one
letter appears twice. To find the cuts in a single scan after recording
last occurrences, keep the furthest last occurrence of all letters
seen so far. We can cut as soon as we reach that position.

## 2. How to write any filtration

Start with a nonempty finite set U of basis labels. Suppose the
distinct stage sets form a chain

```math
\varnothing=F_0\subsetneq F_1\subsetneq\cdots\subsetneq F_k=U.
```

An **adapted basis** means that the vectors labelled by each stage
form a basis of that sublattice. Keep those vectors if the actual
sublattices matter. With labels alone we retain which vectors enter
together and in what order.

For each stage list only the labels it adds. Write a single new
label once. For two or more, write them all and repeat the first at
the end. Join the pieces in stage order.

| New labels | Piece | Why it works |
| --- | --- | --- |
| a | a | There is no internal cut. |
| b, c, d | bcdb | The repeated b blocks every internal cut. |

Different pieces share no labels. Exactly the boundaries between
pieces and the two ends are legal cuts. So the solutions are precisely
the supplied stages, including zero and the full lattice.

```pycon
>>> rebuilt = from_roots(f, ["abcd", "", "a"])
>>> "".join(rebuilt.letters), context_equal(rebuilt.term, H)
('abcdb', True)

```

### How short can the word be?

Let $n$ count the labels and $t$ count the blocks with at least two
labels. The construction uses **$n+t$ singleton factors** and
**$n+t-1$ distinct arrows**. We exclude the fixed outer Z terms.

Consider any prerequisite graph on U whose flat solutions are exactly
the given stages. Three requirements give the lower bound.

1. An arrow cannot point back to an earlier block. That earlier
   stage would fail its own test.
2. Within a tied block every vertex needs an incoming arrow from
   another vertex in that block. Otherwise we could add just that
   vertex to the preceding stage.
3. Each pair of consecutive blocks needs a connecting arrow. Without
   it we could skip the first of the two and add the entire second.

The tied blocks need $n-(k-t)$ internal arrows. The bridges need
$k-1$ more. A word of length $m$ produces at most $m-1$ distinct
arrows, so both bounds are attained. This compares prerequisite
graphs and words of singleton factors. It gives no minimum for
unrestricted expressions with grouped factors and subtraction.

The graph argument is the chain case of
[transitive reduction](../neighbors.md#words-for-filtrations).
Here a vertex always requires itself, so a loop costs nothing to omit.

## 3. What can we recover from the solutions?

We can recover **all implied arrows**. Keep the comparison
$u\to v$ if every solution containing v also contains u.

Why does this give exactly the paths in the word graph? Follow any
path backwards from a chosen v. Every vertex on it must have been
chosen. Conversely, take all vertices that can reach v, including v
itself. This selection is a solution because every predecessor also
reaches v. If u cannot reach v, this solution excludes u.

This gives a way to read a general prerequisite graph without trying
every selection. The term and all its arrows must use the frame's
connector. Compute each vertex's set of predecessors along
paths, including the vertex. If two such sets are incomparable, they
are already two solutions that cannot belong to a single chain.
Otherwise these sets together with the empty set are all solutions.
Every nonempty solution is the union of the predecessor sets of its
members, and a finite nested union equals its largest member.

```pycon
>>> show(from_graph(f, H))
['', 'a', 'abcd']
>>> try:
...     from_graph(f, C("a")*C("b") + C("c")*C("d"))
... except ValueError:
...     print("The solutions are not nested.")
The solutions are not nested.

```

The original four arrows and the complete comparison graph have
the same zeros. They can report different reasons for a failed choice.
Keep this distinction when subtracting two graphs.

## 4. Turn the solutions into probability roots

There are two meanings of root here. A solution X makes a graph
empty. A probability root is the nonnegative square root of the
chance that two independent draws both report a given label.

To connect them, give each missing label in each solution one ticket.
Draw uniformly from **all the tickets together**. Choosing a row
uniformly first would be a different experiment.

| Solution | a | b | c | d |
| --- | ---: | ---: | ---: | ---: |
| Empty | 1 | 1 | 1 | 1 |
| a | 0 | 1 | 1 | 1 |
| abcd | 0 | 0 | 0 | 0 |
| **Tickets** | **1** | **2** | **2** | **2** |

There are seven tickets. Two independent draws with replacement
both report b with probability $4/49$. Its probability root is $2/7$.

In general a label first entering at stage $j$ is missing exactly
from stages $0,\ldots,j-1$. It gets $j$ tickets. If $h_v$ counts
the tickets for label v and $M$ is their total, then

```math
q_{vv}=\left(\frac{h_v}{M}\right)^2,
\qquad \sqrt{q_{vv}}=\frac{h_v}{M}.
```

### From tickets back to the lattice

Give each ticket its own coordinate, including both the stage and the
label in its name. The row for v contains ones on its own tickets
and zero elsewhere. Different rows have disjoint support. Add the
library's unit offset to the Gram diagonal, outside the probability
experiment.

```math
G_{uv}=0\quad(u\ne v),\qquad G_{vv}=1+h_v.
```

The [diagonal filtration](../README.md#mathematics-and-exactness)
groups equal squared lengths in increasing order. Since $h_v$ is
the entry index, the original marked stages return.

```pycon
>>> model = experiment(f, one.stages)
>>> model.counts, model.probability_roots
((1, 2, 2, 2), (Fraction(1, 7), Fraction(2, 7), Fraction(2, 7), Fraction(2, 7)))
>>> model.gram
((2, 0, 0, 0), (0, 3, 0, 0), (0, 0, 3, 0), (0, 0, 0, 3))
>>> model.network.ranks, model.network.prefixes == one.stages
((0, 1, 4), True)
>>> len(H.operations), len(model.network.term.operations)
(4, 13)
>>> arrows(model.network.violations("ab")), arrows(one.violations("ab"))
([('c', 'b'), ('d', 'b')], [('d', 'b')])

```

The 13 comparisons include four loops. The four-arrow word still
finds every stage. But counting its arrows would give the wrong
rank for some singleton probes in the [previous chapter](filter-arrows.md).

### Which numbers were lost?

The stages cannot distinguish counts 1, 2, 2, 2 from 1, 3, 3, 3.
We can describe the freedom exactly for disjoint labelled outcomes
with equal weight and the same unit offset.

Give each ticket in row $F_i$ a multiplicity $w_i$. The full row has
no tickets. The count on block $j$ is now

```math
h_j=\sum_{i=0}^{j-1} w_i.
```

Every strictly increasing list of nonnegative integer block counts
comes from one such choice. Put $w_0=h_1$ and
$w_i=h_{i+1}-h_i$ for $1\le i\lt k$. Only the initial multiplicity
may be zero. If all labels must have positive counts, one copy of
each ticket gives the smallest possible population. The first count
is at least one, and each step adds at least one. So $h_j\ge j$.

The total population may also include outcomes with no reported
label. It must be positive and cover all the labelled tickets.
This extra number matters when the labels cover only part of a walk.

## 5. Return to the sieve

Use the original marks in the order shown in the figure. The
first sieve filter has counts 0, 1, 1, 1. The original walk has
46 oriented edges. Three of these outcomes carry one of our four
marks. The other 43 outcomes still belong in the denominator.

```pycon
>>> from lattice_filtration_equations.filter_arrows import sieve_network
>>> axes = ((7, "D"), (7, "R"), (5, "R"), (5, "D"))
>>> marked = Frame(axes)
>>> sieve = sieve_network(12, [5, 7], frame=marked)
>>> word = from_graph(marked, sieve.term)
>>> def spell(w):
...     return "".join("abcd"[axes.index(v)] for v in w.letters)
>>> spell(word)
'abcdb'
>>> saved = experiment(marked, word.stages, weights=(0, 1), population=sieve.mass)
>>> saved.counts, saved.probability_roots
((0, 1, 1, 1), (Fraction(0, 1), Fraction(1, 46), Fraction(1, 46), Fraction(1, 46)))
>>> context_equal(saved.network.term, sieve.term)
True
>>> saved.probability_roots == tuple(sieve.roots(n)[int(s == "D")] for n, s in axes)
True

```

With two draws, R means even deletion parity and D means odd.
The block counts become 0, 1, 2. There are now $46^2$ possible
ordered outcomes.

```pycon
>>> pair = sieve_network(12, [5, 7], draws=2, frame=marked)
>>> next_word = from_graph(marked, pair.term)
>>> spell(next_word)
'abcdc'
>>> saved2 = experiment(marked, next_word.stages, weights=(0, 1, 1), population=46**2)
>>> saved2.counts, saved2.network.ranks
((0, 1, 2, 2), (0, 1, 2, 4))
>>> saved2.probability_roots == tuple(pair.roots(n)[int(s == "D")] for n, s in axes)
True

```

**What changed when the last letter changed?** The short word gained
the arrow d to c. Yet in the complete comparison graph that arrow was
already implied by the path d to b to c. The complete graph only
lost arrows.

```pycon
>>> arrows(two.term - one.term)
[('d', 'c')]
>>> new = experiment(f, two.stages).network
>>> arrows(new.term - model.network.term)
[]
>>> arrows(model.network.term - new.term)
[('c', 'b'), ('d', 'b')]

```

Use the word to test membership. Use the complete comparisons to
ask which requirements changed. Keep counts and normalization to
reproduce the numerical probability roots.

## What the round trip preserves

The word determines the marked stages. Keeping the original adapted
basis identifies their spans in the original lattice. The ticket
construction supplies a diagonal example with those same stages.
It need not preserve the original metric, the walker trajectories or
an overlapping pair of probability columns. For example, the
[word filter with first direction L − 2R](filter-arrows.md#word-probabilities-can-need-a-mixed-direction)
needs its basis labels to retain the meaning of that direction.

- [Lean](../lean/LatticeFiltration/FiltrationWords.lean) checks the
  cut criterion on positions, the recovery of reachability from roots
  and the order of the unit-offset absence counts.
- [Python tests](../tests/test_filtration_words.py) check all 4,096
  loop-free directed graphs on four labels. They give 75 distinct
  nested solution families. Independent enumeration of covering words
  of lengths four through six finds 24 families with shortest length
  4, 45 with length 5 and 6 with length 6.
- The minimum-size proof, ticket interpretation and classification
  of multiplicities are written arguments. The code materializes the
  labelled tickets and is intended for small examples.

```bash
python -m lattice_filtration_equations.filtration_words
python -m doctest doc/filtration-words.md
python -m unittest discover -s tests -p test_filtration_words.py -v
lake build LatticeFiltration.FiltrationWords
```

[Next chapter](population-counts.md) Recover the possible populations
when only the marked stages and probability roots survive.

[Try the question](../research/questions.md#can-we-read-the-counts-without-the-denominator) · [Example index](examples/categorical-foundations.md#subtraction-and-roots)
