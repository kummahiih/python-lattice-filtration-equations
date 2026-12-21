# Connections between chapters

[Questions](questions.md) · [Observations](observations.md) · [Failed ideas](failures.md)

For each connection, name the operation that transfers between examples.
Write down one thing that changes and a test that could expose the change.

## From a median to a majority

Tick a box when a count reaches its threshold. A majority of three
bags ticks it exactly when the median count reaches it. This turns
the [rule for selection roots](../doc/discard-roots.md#why-the-vote-is-necessary)
into a [test on possible counts](../doc/count-equations.md#when-do-the-boxes-work).
If the test fails, the [word equation](../doc/filtration-words.md)
can still record successive changes between the answers.

## From a block measurement to the population

[CXCIX](../doc/filter-arrows.md#how-to-keep-the-numerical-values)
reads a count from a squared quotient covolume. [CC](../doc/filtration-words.md#which-numbers-were-lost)
turns differences of counts into ticket weights. [CCI](../doc/population-counts.md)
connects the two. A positive count and its exact probability root
give the population by division. Multiplying every root by that
population recovers the counts for every block.

## From solutions to a probability lattice

The [directed filter](../doc/filter-arrows.md) tests a selection by
looking for missing prerequisites. A [short word](../doc/filtration-words.md)
keeps the solutions. The solutions recover reachability. A label
entering in stage j is absent from exactly j solutions. Give each
absence a distinct coordinate and the unit-offset Gram has diagonal
entry j + 1. The original order follows.

Distinguish a missing label in a solution from a missing arrow in a
graph. The first builds the probability experiment. The second can
tell us which ties have split.

## From axes to probabilities

[The origin lattice](../doc/probability-root.md) keeps the two groups
on separate axes. A directed comparison says that one enters no later
than the other. Subtract the comparison graph from the requested
R to D arrows. Each surviving request marks one excess retained origin.

To get numerical roots use the rank of the entry stage to look up
its quotient volume. Equal orthogonal lengths let us recover the
common count in that block. The walk supplies the normalization.
The [word lattice](../doc/word-origins.md) can have overlapping columns,
so its first direction can be a combination such as L − 2R.

[See the two graphs](../doc/filter-arrows.md) · [A failed shortcut](failures.md#one-pass-through-a-filter)

## From subtraction to the gaps in a word

Use one b to divide the a’s into left and right sets. For a selection
X of a’s, the product `(X-left)*(X-right)` draws an arrow across that
b for every pair on opposite sides. Label each copy with the b that
produced it. In `abba` the two b’s otherwise draw the same arrow.

With all a’s selected, the arrow count equals the mixed Gram entry
in [CXCVII](../doc/word-origins.md). With just two consecutive a’s
selected, it counts the intervening b’s. This extra choice separates
`abbaaab` from `baaabba`, whose pooled probability tables agreed.

[Recover the word](../doc/discard-roots.md#arrow-counts-recover-the-gaps) ·
[Python](../src/lattice_filtration_equations/word_cuts.py)

## From walkers to words

[Probability roots](../doc/probability-root.md) count origins of a
walker. [Word lattices](../doc/simon-congruence.md) record which ordered
pairs occur. What happens if a position in a word plays the role of the
hidden origin?

| Walker experiment | Word experiment |
| --- | --- |
| Fix a row where two walkers arrive. | Fix one hidden occurrence of `b`. |
| Sort the eligible edges into two groups. | Sort the `a` positions into left and right. |
| Take the roots of same-group probabilities. | Read the fractions of positions on each side. |
| Compare the groups across rows. | Take inner products of the two columns across hidden positions. |

The word experiment gives every hidden occurrence the same weight.
It uses independent draws with replacement. These are choices in the
word model. They do not follow from a walk on a graph.

**Try it.** Replace every letter label by its position and letter
before forming the optional product. Two identical letters now leave
different edges. Count incoming and outgoing edges from the other
letter. These counts give the columns used by the filter.

[From category terms to a lattice and back](../doc/word-origins.md) ·
[Python](../src/lattice_filtration_equations/word_origins.py)

## From a reset to a missing reading

In the [dyadic tower](../doc/root-tower.md), lengths 7 and 15 both
start with three ones. Only the first row disappears after three
halvings. A zero reading and an absent row mean different things.

The same distinction matters here. In `aabb` the observers never
disagree. In `aaaa` there is no `b` to choose. The program returns zero
for the first experiment and rejects the second.

[Try recording the filter as the word grows](questions.md#what-can-we-learn-by-watching-a-word-grow)

## A question to carry to other chapters

The [overlapping error example](../doc/sieve-overlap.md) separates
recovering a state from identifying which error occurred. For words,
separate recovering a count from identifying the whole word.
[Two different words](failures.md#both-choices-of-hidden-letter) give
identical tables for both hidden letters. They agree on all triple
counts, so the smaller goal is still possible.
