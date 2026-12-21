# Observations

[Questions](questions.md) · [Connections](connections.md) · [Failed ideas](failures.md)

Record the smallest example that shows the effect. Say which part is
proved and which part was checked on examples.

## Twelve bags and two answers

For two tied labels displayed as 0.04, the population can be
23 through 28 or 45 through 50 under a cap of 50. The first six
bags give one outcome per label and the other six give two.
The [two-root equation](../doc/count-equations.md) sees the two
count vectors. The [rounding intervals](../doc/rounded-roots.md)
retain all twelve populations.

## Two bags with the same roots

Double every ticket in the seven-ticket experiment. The counts
become 2, 4, 4, 4 and the population becomes 14. The probability
roots and the legal cuts of `abcdb` stay the same. The squared
length of b changes from three to five. That one reading identifies
the second bag if we know which axis we measured.

[Why every multiple works](../doc/population-counts.md#which-populations-work)

## Seven tickets from three solutions

The solutions of the word `abcdb` are the empty choice, a and abcd.
Counting how often each label is absent gives 1, 2, 2, 2. Draw one
of the seven absent cells uniformly. The probability that two independent
draws both give b is 4/49. Its root is 2/7.

The unit-offset diagonal Gram has entries 2, 3, 3, 3. It gives the
same three stages. To reproduce the earlier sieve values we need
the original counts 0, 1, 1, 1 and population 46.

[Derivation](../doc/filtration-words.md) · [What the short word loses](failures.md#subtracting-short-words)

## When a tie splits

At cutoff 12 with arrivals 5 and 7, changing from one draw to two
removes R₅ → R₇ and D₅ → R₇. These are precisely the missing
requirements for the new rank-two stage in the old filter.

With independent draws grouped by deletion parity, the comparison
graph stays fixed from draw two onward. The probabilities can keep
changing. At arrival 3 and cutoffs 12 and 18, one-draw comparisons
also agree, but the roots are 1/23 and 3/80 respectively.

[Derivation](../doc/filter-arrows.md) · [Read the order and lengths separately](connections.md#from-axes-to-probabilities)

## Which selections can be roots?

The product `(X-A)*(X-B)` draws one arrow per pair of exceptions.
To make exactly A and B roots, count missing labels as exceptions too
and close both outer ports. The determinant of the resulting unit-regularized
incidence Gram equals one plus the arrow count.

For this particular two-root expression we can hide the endpoints.
Try each label once. Keep a change only if the arrow count drops.
Start the second pass at the complement of the first answer.
[Both roots can be recovered](../doc/discard-roots.md#can-we-find-the-roots-just-by-counting-arrows)
in at most two counts per label plus two starting counts.

On a fixed ordinary frame, a root family for a flat X must include
the majority vote of every three of its members. That test also
suffices. Of the 256 possible lists of selections on three labels,
166 pass. The [tests](../tests/test_discard_roots.py) compare the
compiler with repeated voting.

[Read the derivation](../doc/discard-roots.md) ·
[Change what the observer sees](questions.md#how-much-does-an-arrow-count-tell-us)

## One hidden position

Both words have three copies of `a`, two of `b`, three pairs `ab` and
three pairs `ba`. Count a pair by choosing positions in increasing order.

| Word | Number of a’s before each b | Ways to read aba | Chance of disagreement |
| --- | --- | --- | --- |
| `ababa` | 1, 2 | 4 | 4/9 |
| `baaab` | 0, 3 | 0 | 0 |

In `ababa`, the first `b` has one `a` on the left and two on the right.
That gives two ways to put it in the middle of `aba`. The next `b`
gives two more. In `baaab`, each `b` has an empty side.

If the observers pick their hidden positions independently, the chance
of disagreement is 1/2 for **both** words. Sharing the same position is
what makes the first measurement useful.

## A change in the filter

With equally likely sides and two independent lattice directions,
the difference of the two columns enters first exactly when the chance
of disagreement exceeds **3/8**. Equality keeps the two directions together.

| Word | Disagreement | Ranks of the stages |
| --- | --- | --- |
| `baaab` | 0 | 0 → 2 |
| `abaaba` | 3/8 | 0 → 2 |
| `ababa` | 4/9 | 0 → 1 → 2 |
| `aba` | 1/2 | 0 → 1 |

The last row has two identical columns. Its lattice has only one direction.

[Proof and category equations](../doc/word-origins.md#when-does-a-new-stage-appear) ·
[Finite Lean results](../lean/LatticeFiltration/WordOrigins.lean)

## When one side is more likely

The [equal-side rule](#a-change-in-the-filter) needs its assumption.
In `aabaabba` and `abaababa`, the chance of disagreement is 28/75.
The first filter picks out the right column first. The second keeps
both columns together.

A single extra number explains the difference. One observer says
left with probability 2/3 in the first word and 8/15 in the second.
Together with the disagreement rate that fixes every entry of the
report table. [Derivation and examples](../doc/word-origins.md#what-if-one-side-is-more-likely)

## What the two tables retain

**Written result.** With both letter totals known, hiding `b` and then
hiding `a` gives enough information to count every three-letter
subsequence. Three extra probabilities suffice for all four-letter counts.
The [chapter](../doc/word-origins.md#four-letters) explains the extra questions.

**Finite check.** The [tests](../tests/test_word_origins.py) independently
enumerate positions in all 494 words of length at most eight containing
both letters. Run them from the repository root after installation.

```bash
python -m unittest discover -s tests -p test_word_origins.py -v
```
