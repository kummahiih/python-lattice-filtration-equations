# Cancelling the main height at the selected rank in the shortened Alpöge–Claude argument

[PDF](selected-rank.pdf) · [LaTeX](selected-rank.tex) · [BibTeX](references.bib) · [Referee checks](review.md) · [Papers](../README.md)

Research draft for author review, 28 December 2026. The byline follows the
existing manuscripts. An AI assistant prepared the draft, the source
comparisons and checks. No external submission has been made.

## What to read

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
provides the same ten records for reuse. No shell escape, network,
external figures or bibliography processor is needed.

```bash
pdflatex -interaction=nonstopmode -halt-on-error selected-rank.tex
pdflatex -interaction=nonstopmode -halt-on-error selected-rank.tex
python -I -S -B verify.py | diff -u expected-output.txt -
```

[The exact checks](verify.py) use standard-library fractions. They
enumerate the residue image in the plane example, parametrize scalar
inputs by the three slacks, and maximize accumulated cost by integer
deficit with a variable block parameter. See the [expected counts](expected-output.txt).
These finite tests include overshoots, negative completion parameters
and equality cases. The proofs of the universal statements are in the
paper. No Python package or Lean installation is needed for these tests.
