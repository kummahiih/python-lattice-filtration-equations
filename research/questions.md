# Questions to try

[Home](../README.md) · [Observations](observations.md) · [Connections](connections.md) · [Failed ideas](failures.md)

Start with one small example. Guess what will happen before opening the calculation.
A useful answer can be a pair of objects that look the same to the current test.

## What should we measure next?

Two sensors match a third sensor once each. Did they match the same
signal? Keep the signal labels in a category equation and see how many
new directions the third sensor adds. Can a single triple count still
settle the rank at phase radius four? Would you choose a different
count if you already knew the pair readings?

[Try the experiment](../doc/overlap-information.md) · [See the two maps](../doc/overlap-information.md#what-does-one-map-add)

## When can three plausible reports be inconsistent?

Try tied roots 1/72, 1/120 and 1/216 at rows 3, 5 and 9. If every
pair has exactly one solution, must the reports describe one run?

[Check the triple](../doc/cutoff-recovery.md#each-pair-has-a-unique-answer-and-the-triple-has-none)

## How many sieve probability roots are enough?

Row 3 allows cutoffs 38 and 42. Row 9 allows 42 and 58. Together they
identify 42. Over a given range, what is the smallest set of rows whose
exact probability roots determine the cutoff? Can fewer rows determine
a chosen property of the lattice?

[See the four-row experiment](../doc/cutoff-recovery.md) · [Try a different target](../doc/observation-lattices.md) · [Run the category equation](../doc/overlap-information.md#two-sieve-rows-recover-one-cutoff) · [Recover one row](../doc/tied-roots.md)

## Can one reading reveal an entire sampled history?

At successive poles 1/2 and 2/3, the integer inputs 1 and −1 give
readings 1/2 and 0. What changes if we reverse the poles? For two
coupled states, how many distinct fractional histories disappear when
we observe only the final output?

[Check the scalar example](../doc/sampled-filter.md#6-changing-the-clock-can-hide-a-fractional-reading) · [Parallel research direction](../doc/examples/sampled-systems.md)

## Can the possible counts be roots of a category equation?

Two labels can have one outcome each or two each. Tick a box for
every threshold reached. Can the old two-root equation reject the
mixed case? What happens with three labels when the total is capped?

[Try the boxes](../doc/count-equations.md) · [Review the product](../doc/discard-roots.md#how-to-get-exactly-two-roots)

## What if the probability roots are rounded?

Two labels enter together and both roots round to 0.04 to the nearest
hundredth, with halfway cases rounded up. Allow unlabelled outcomes
and at most 50 outcomes in all. Which populations still work? What
if the squared quotient covolume is nine?

[Compare with exact roots](../doc/population-counts.md#recover-the-original-sieve-population) · [Check the intervals](../doc/rounded-roots.md)

## Can we read the counts without the denominator?

Keep the marked order and the exact nonnegative probability roots.
In a uniform experiment with disjoint label supports, which population
sizes and integer counts can give those observations? Start with
1/7, 2/7, 2/7, 2/7. Now allow outcomes that carry no label and try
0, 1/46, 1/46, 1/46. What changes if we also know one block length?

[How the experiment is built](../doc/filtration-words.md#4-turn-the-solutions-into-probability-roots) · [Recover the counts](../doc/population-counts.md)

## Can one letter create a stage?

Write `abcdb`. Cut it so that no letter occurs on both sides.
Write down the distinct letters on the left of each legal cut,
including the two ends. Now repeat with `abcdc`.

What new choice became possible? How many letters do you need
to make exactly the same choices if every label must occur?

[See the cuts](../doc/filtration-words.md) · [Check the counts](observations.md#seven-tickets-from-three-solutions)

## Which two arrows disappear?

At cutoff 12 use arrivals 5 and 7. Draw one arrow from every axis
to each axis entering at the same time or later. Skip the loops.

- First D₇ enters alone. Then R₇, D₅ and R₅ enter together.
- Now let R₇ enter after D₇ and before the other two.

Which arrows disappeared? Try selecting just D₇ and R₇. Which
omitted axes point into this selection before and after the change?

[See the diagram](../doc/filter-arrows.md) · [Check the result](observations.md#when-a-tie-splits)

## Can you choose the roots?

There are three labels, a, b and c. Take a selection X and build an
expression from X, fixed ordinary graphs, addition, subtraction and
multiplication. Keep the labels fixed. A root gives an empty graph.

Can you make the roots exactly the singletons a and b? Now require
exactly the three singletons a, b and c. The empty selection must fail
both times. Before trying more factors, draw the surviving ports after
each subtraction.

[Try two roots](../doc/discard-roots.md#how-to-get-exactly-two-roots) ·
[Why three can fail](failures.md#adding-a-third-factor)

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

## Does the same disagreement rate always give the same stages?

Start with `abaaba`. The two sides are equally likely and disagreement is
exactly at the point where the filter can change. Move one `b` across
one `a`. The sides are now unequal.

Compare `aabaabba` with `abaababa`. Both have five a’s, three b’s and
the same chance of disagreement. Which word has a shorter right column?
Will it be short enough to create an extra stage?

[See the result](observations.md#when-one-side-is-more-likely) ·
[Check the calculation](../doc/word-origins.md#what-if-one-side-is-more-likely)

## Open in this project

### Can we build the equation before listing the counts?

Take two entry blocks of known widths. Can we turn the rounded
readings and population cap directly into forbidden pairs of boxes?
Try eliminating the population first. How many arrows are needed?

[Why an equation exists](../doc/count-equations.md#why-two-entry-blocks-always-work)

### How much of the metric must we keep?

In the [word experiment](../doc/filter-arrows.md#word-probabilities-can-need-a-mixed-direction)
keep both letter totals, the first direction if there is a split,
and the squared covolume of every stage. Can two different pooled
report tables still give the same data? Try words with two a’s.
What extra measurement would distinguish the tables?

### How much does an arrow count tell us?

[Six probes](../doc/discard-roots.md#can-we-recover-the-equation-from-a-few-inputs)
suffice for eight labels if we see the output graphs. Now hide all
endpoints. Return just the number of arrows, counting loops once.

For the [two-root product](../doc/discard-roots.md#can-we-find-the-roots-just-by-counting-arrows)
two passes suffice to recover both roots. How few counts suffice
in the worst case? Can the inputs all be chosen in advance?

For an arbitrary expression in the same grammar, can a short list of
counts determine the count on every input? Which different equations
give the same counts forever? Start with three labels.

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
