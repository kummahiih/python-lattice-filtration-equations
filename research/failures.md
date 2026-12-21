# Failed ideas and counterexamples

[Questions](questions.md) · [Observations](observations.md) · [Connections](connections.md)

Keep the claim that failed, the exact observation allowed and the
smallest counterexample found so far. Where possible, change one rule
and try again. Word counts below allow gaps between letters.

## A vote that exceeds the budget

**Guess.** Give each label a box for every count threshold. An
ordinary equation can always accept exactly the possible counts.

**Counterexample.** The bags (0, 3, 5), (1, 2, 5) and (1, 3, 4)
have eight outcomes each. All display 0, 0, 1 to the nearest unit.
The boxes vote for (1, 3, 5), which needs nine outcomes.

**Change.** [Record signed steps between answers](../doc/count-equations.md#a-word-that-always-works)
and ask which prefixes are legal.

## Mistaking the least population for the original one

**Guess.** The least common multiple of the reduced denominators
gives the population that generated the observations.

**Counterexample.** At cutoff 12, keep arrival 3 alone. Both
roots are 1/23. The two counts are actually 2 and 2 out of 46.
The reduced fractions have lost a common factor of two.

**Change.** Keep all positive multiples until a measurement
distinguishes them. The squared quotient covolume is nine here.

[Run the reconstruction](../doc/population-counts.md#recover-the-original-sieve-population)

## Subtracting short words

**Guess.** If the words give the right stages, subtracting their
graphs will tell us which dependencies changed.

**Counterexample.** Replace `abcdb` by `abcdc`. The second word has
a direct arrow d → c. The first word already has the path d → b → c.
The complete graphs gain no comparison and lose c → b and d → b.

**Change.** Restore all comparisons from the solutions before
subtracting. Keep the short word for testing whether a selection
is a stage.

[Run the example](../doc/filtration-words.md#5-return-to-the-sieve)

## One pass through a filter

**Guess.** As in the two-root product, visit each axis once and keep
a flip only if it reduces the number of violations.

**Counterexample.** At cutoff 9 the one-draw filter has blocks of
sizes 3, 4 and 1. Call the middle labels a, b, c, d and the last
label e. Choose the first block plus c, d, e. There are six violations.
Try c, e, d, a, b in that order. Dropping c would keep six, so
leave it. Dropping e leaves four and dropping d leaves three. Neither
a nor b helps. The first block is already correct. A second visit
to c removes all three violations.

**Change.** Repeat until no improvement is possible. This always
reaches a stage for the [directed order graph](../doc/filter-arrows.md).
For a choice with a violation, pick an earliest missing axis and a
latest selected axis. Let p count missing axes in the first of their
blocks and q count selected axes in the second. Adding the missing
axis creates at most p − 1 violations and removes at least q.
Dropping the selected axis creates at most q − 1 and removes at
least p. At least one move strictly improves the integer count.
This works even when both axes belong to one block.

## Adding a third factor

**Guess.** Add a third symmetric difference factor to get three roots.

**Counterexample.** Use the three singleton labels. When X equals the
first choice the first difference is empty. The next two factors can
still connect to each other. Closing the outer ports leaves those arrows.

There is a stronger obstruction. Every expression in the
[fixed grammar](../doc/discard-roots.md#can-we-prescribe-any-list-of-roots)
that accepts all three singletons must accept their majority, the
empty selection. This is a limit of the available observations.

**Change.** Allow the empty selection too. Then draw all arrows
between the selected vertices and subtract the diagonal. The graph
is empty exactly when the selection has at most one label.

## One choice of hidden letter

**Guess.** Hiding `b` and sampling two `a` positions tells us all triple counts.

**Counterexample.** `abbaabab` and `baaabbba` each contain four of
each letter. They give the same two-observer table with `b` hidden.
The count of `bab` is 11 in the first word and 9 in the second.

**Change.** Repeat with `a` hidden. The new mixed entry counts `bab`.

## Both choices of hidden letter

**Guess.** The two tables identify the whole word.

**Counterexample.** `abbaaab` and `baaabba` have the same letter totals
and both tables agree. The first has six copies of `abab`. The second
has none.

**Change.** Ask three observers whether their `a` is before the same
hidden `b`. The probability of three yes answers is 11/32 versus 9/32.

## Three identical questions

**Guess.** Three observers who all sample the opposite letter can
recover all four-letter counts if we try both hidden letters.

| Word | Copies of aabb | Successful mixed reports out of 8,100 |
| --- | --- | --- |
| `abababbbaaabaababba` | 189 | 488 |
| `baaabbbaabbabaaabab` | 190 | 490 |

For both choices of hidden letter the chances of one, two or three
left answers all agree between words. They determine every reply
pattern through three draws. For example, the chance of left, left,
right equals the chance of two left answers minus the chance of three.

**Change.** Keep the hidden `b`. Ask two observers for an `a` before it
and one for a `b` strictly after it. The change in the last column
detects the extra copy of `aabb`.

[Derivation](../doc/word-origins.md#four-letters) ·
[Independent counts](../tests/test_word_origins.py) ·
[Next question](questions.md#how-far-can-one-hidden-position-take-us)
