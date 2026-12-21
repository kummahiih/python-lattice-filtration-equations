# Questions to try

[Home](../README.md) · [Observations](observations.md) · [Connections](connections.md) · [Failed ideas](failures.md)

Start with one small example. Guess what will happen before opening the calculation.
A useful answer can be a pair of objects that look the same to the current test.

## Can you tell these words apart?

`ababa` and `baaab` have the same letter counts. They also have the same
counts for every ordered pair of letters, even when the letters in a pair
can be far apart.

Choose a hidden `b`. Two people each pick an `a` at random. They can pick
the same one. Each reports whether their `a` is before the hidden `b`.

**In which word can the two people disagree?** Draw the two choices of
`b` on paper. Then try giving each person an independently
chosen `b`.

[See the counts](observations.md#one-hidden-position) ·
[Run the experiment](../doc/word-origins.md)

## Open in this project

### What is the smallest change that creates a new lattice stage?

Start with `abaaba`. The two sides are equally likely and disagreement is
exactly at the point where the filter can change. Move one `b` across
one `a`. The sides are now unequal.

Can the chance of disagreement still predict the first direction?
Try finding two words with the same letter totals and disagreement but
different filter ranks. Record the first direction as well as the ranks.
[Starting calculation](../doc/word-origins.md#when-does-a-new-stage-appear)

### What can we learn by watching a word grow?

Read a word one letter at a time. At each step keep only the ranks of
the stages for each choice of hidden letter. Mark a missing experiment
separately. Keep the final letter totals.

Which different words have the same record? Does adding the first
direction whenever there is a split help?
[Why disappearance matters in another experiment](../doc/root-tower.md)

### How far can one hidden position take us?

We can recover all four-letter counts by letting one observer ask about
a different letter. Try five letters. With a single hidden position, let
each of up to four observers choose which letter to sample and which
side to test. Include ties as a separate outcome.

Find two words that give the same reports but different five-letter
counts, or show how to read those counts from the reports.
[What went wrong with identical questions](failures.md#three-identical-questions)

## When adding a question

Give one small input, one rule for what the observer may see and one
way an answer could fail. Link the earlier chapter that prompted it.
Once checked, put the result in [observations](observations.md) or
[failed ideas](failures.md) and leave a link here. “Open” describes
the state of this repository. Check the literature before claiming novelty.
