# Cancelling the main height at the selected rank in the shortened Alpöge–Claude argument

[PDF](selected-rank.pdf) · [LaTeX](selected-rank.tex) · [BibTeX](references.bib) · [Referee checks](review.md) · [Papers](../README.md)

Research draft for author review, 29 December 2026. The byline follows the
existing manuscripts. An AI assistant prepared the draft, the source
comparisons and checks. No external submission has been made.

## From the sieve to the determinant

Read the first four pages in order. The same calculation changes form
each time we ask a more precise question.

| Page | Question | Calculation |
| --- | --- | --- |
| 1 | Which arrows survive? | [Row 3 after row 2](../../doc/sieve-family.md#keep-the-prime-test) has one new target, 9. The [category equation](../category-equations/README.md) tests for extra, repeated and missing targets. |
| 2 | How many independent directions survive? | Two vectors with different labels can agree modulo the old span. In the [five shifts](../../doc/orbit-overlap.md#3-a-lattice-from-whole-period-shifts), 30 entries give 25 independent indicators with squared volume 32. |
| 3 | What must we pay for one more direction? | Using the axes for 27 and 75, the [two inclusion paths](../../doc/shared-obstructions.md#execute-the-inclusion-triangle) agree. The second vector costs a factor of three once the first is included. |
| 4 | Why keep a determinant before completion? | Correcting its logarithm for the denominators gives a nonnegative bound. We can now divide by the number of vectors we actually chose. |

For the selection step in the RH argument, follow the quotient in §1.2
to §7 and the average overlap in §9. The sieve tells us which directions
are new in a coordinate example. Theorems A and B give the arithmetic
control needed for the forms. Theorem C still uses a completed basis.

## The short proof and the optional estimates

Sections 1–4 give the short proof. For a list of rank $M$, let $V$
bound its log squared covolume and $\delta$ its logarithmic index.
Apply the product formula to the untwisted Gram determinant on this
list, keeping the arithmetic comparison on the completed space.
The resulting $V+2\delta\ge0$ permits division by $M$ in the last
comparison. With the original selection one gets $r\le4E+2\delta/M$.
The bounds in the two editions already give the required prime-sum
inequality. No claim about the full proof of RH is made here.

Sections 5–7 separate the sharp scalar completion cost $(D-M)K/D$
from changes in selection. The reserve estimate gives $\delta\le6ME$
and hence $r\le16E$. A fixed block parameter gives $12E$.
Earlier stopping gives $8E$ conditional on the intermediate bounds
inside C. Sections 8–9 discuss precedents, scope and normalizations.

- [Line-by-line comparison](../../research/upstream/editions.md)
  covers both upstream proofs, including the seven readable sign lemmas.
  Section 4 of the paper compares Rubinstein (9.14)–(9.17) and Banks §8.
- [Lean checks and their limits](../../research/upstream/selected-replay.md)
  distinguish the local proof, the reduced replays, the full readable
  application and both proposed replacements.
- [Research neighbors](../../neighbors.md#comparing-at-the-selected-rank),
  [CCXXIV](../../doc/shared-obstructions.md) and
  [CCXXV](../../doc/gram-floor.md) give the background and earlier results.

## Reproduce the draft

From this directory use pdfLaTeX with AMS packages, Palatino, Helvetica,
Latin Modern, microtype, hyperref, fancyhdr, booktabs, tabularx and geometry.
The typeset references are included in the source. The BibTeX file
provides the same fifteen records for reuse. No shell escape, network,
external figures or bibliography processor is needed.

```bash
pdflatex -interaction=nonstopmode -halt-on-error selected-rank.tex
pdflatex -interaction=nonstopmode -halt-on-error selected-rank.tex
python3 -I -S -B verify.py | diff -u expected-output.txt -
```

[The exact checks](verify.py) need Python 3.10 or later. They test all
4,096 label sets, build the indicator lattice and compare the inclusion
and clearing matrices using exact arithmetic. They also
enumerate the residue image in the plane example, parametrize scalar
inputs by the three slacks, and maximize accumulated cost by integer
deficit with a variable block parameter. See the [expected counts](expected-output.txt).
These finite tests include overshoots, negative completion parameters
and equality cases. The proofs of the universal statements are in the
paper. No Python package or Lean installation is needed for these tests.

## Run the category equation

With the project installed, use the actual terms on the 12 labels.
The second test removes everything new from the trial set, leaving
exactly its overlap with row 2. Compare the unique root with the row
returned by the ordered sieve. The standalone script above checks
the same equation independently with ordinary sets.

```pycon
>>> from itertools import combinations
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> from lattice_filtration_equations.semantics import context_equal
>>> from lattice_filtration_equations.sieve_family import stage_rows
>>> frame = Frame(range(1, 13))
>>> C = frame.C
>>> rows = stage_rows(12, 0)
>>> A, B = C(*rows[2]), C(*rows[3])
>>> def root(labels):
...     X = C(*labels)
...     errors = (X - B) + (X - (X - A)) + (B - (A + X))
...     return context_equal(errors, C())
>>> trials = (s for k in range(13) for s in combinations(frame.labels, k))
>>> solutions = [s for s in trials if root(s)]
>>> solutions
[(9,)]
>>> frozenset(solutions[0]) == stage_rows(12, 3)[3]
True
>>> frame.state(C(3) * C(9)).edges
frozenset({(3, 9)})

```
