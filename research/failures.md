# Failed ideas and counterexamples

[Questions](questions.md) · [Observations](observations.md) · [Connections](connections.md)

Keep the claim that failed, the exact observation allowed and the
smallest counterexample found so far. Where possible, change one rule
and try again. All counts below allow gaps between letters.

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
