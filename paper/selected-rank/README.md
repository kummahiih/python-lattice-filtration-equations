# Why the main height cancels

[Updated manuscript (19 pages)](selected-rank.pdf) · [LaTeX](selected-rank.tex) · [Bibliography](references.bib) · [Review](review.md) · [Proof guide](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/PROOFS.md)

*Cancelling the main height at the selected rank in the shortened Alpöge–Claude argument*

Pauli Rikula · 29 December 2026

**This paper simplifies the final comparison in the shortened Alpöge–Claude
proof of the Riemann hypothesis.** One edition estimates the sign of the
main height. The other estimates how big a term containing that height
can be. Both can use the same short comparison without either estimate.
Theorems A, B and C still do the arithmetic work.

[Journal v2](https://certxiv.org/abs/certxiv:2612.00210v2) · [Journal v1](https://certxiv.org/abs/certxiv:2612.00210v1) · [All research papers](../README.md#published-papers)

The [published v2 PDF](https://github.com/kummahiih/python-lattice-filtration-equations/blob/87c6d396bdbb19a47c717451716e2ab17a9e35e3/paper/selected-rank/selected-rank.pdf) cites proof revision
[`f90400a8a6ab`](https://github.com/kummahiih/grh-lean-selected-rank/tree/f90400a8a6ab8f69231b6e7ef05d1abdb1bc981c).
For v2, certXiv [verified the default Lean targets](https://certxiv.org/objects/verifications/job-dc9a3823da0c/RY7567ZNGNL3IR75FYW5UBJFMB/report.json)
at [`88e13c0cb409`](https://github.com/kummahiih/grh-lean-selected-rank/tree/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe) with Lean 4.35.0 (TCB-0).

The manuscript in this folder updates page 13 with the successful
readable build that was pending in the published v2 PDF. Its proof links
point to [`b738c6420e20`](https://github.com/kummahiih/grh-lean-selected-rank/tree/b738c6420e2011a7289d6441b3a15de5337eaa4b).
The guide below includes the extra declaration checked in the v2 replay.

Page 1 gives the comparison and its three hypotheses. Pages 2–4 explain
where the proof comes from. Start with [row 3](#start-with-the-ordered-sieve)
or go straight to [the cancellation](#the-cancellation-in-one-line).
Pages 7–8 compare the two arithmetic arguments. Page 13 separates the
journal replay, the reduced checks and the three full builds.

The goal is to bound an error in a weighted sum over primes. Call that error
$r$. Two estimates contain the same quantity $H$, called the **main
height**. We would like to subtract the estimates so that $H$ disappears.

The difficulty is that the two estimates count different things. One counts
the $M$ independent vectors we chose. The other counts all $D$ dimensions
of the target space. If we choose two vectors in a three-dimensional space,
the first estimate contains $2H$ and the second contains $3H$.

**The key step is to show that a corrected volume bound is nonnegative.**
Dividing a nonnegative number by two gives at least as much as dividing it
by three. That small observation lets us compare the estimates at the same
scale.

## Start with the ordered sieve

Work with the labels 1 through 12. Draw arrows from 2 to its larger
multiples, then do the same for 3. The first prime to reach a target
keeps it. The fixed arrows from 1 play no part in this calculation.

| Row | Before pruning | Reached earlier | Keep |
| --- | --- | --- | --- |
| 2 | 4, 6, 8, 10, 12 | none | 4, 6, 8, 10, 12 |
| 3 | 6, 9, 12 | 6, 12 | **9** |

The **category equation** asks what row 3 should keep. Let $A$ and $B$
be the two original rows and $X$ a proposed answer. For now each term
has labels on both sides and no arrows. With these terms, plus means
union and minus means set difference. The right side has no labels.

```math
(X-B)+(X-(X-A))+(B-(A+X))=C(\varnothing).
```

Read the three terms from left to right.

1. Does $X$ include anything outside row 3?
2. Does $X$ repeat anything row 2 already claimed?
3. Is there anything in row 3 that neither row 2 nor $X$ covers?

All three answers must be no. Trying 6 repeats 6 and misses 9. Keeping
only 9 works. In the product `C(3) * C(9)` the star draws the arrow
from 3 to 9. The [executable equation](verify.py) checks every possible choice on
the twelve labels. It implements a term as two sets of exposed labels
and a set of arrows. The calculation uses only the Python standard
library.

Try this in a Python interpreter in the same directory as `verify.py`.

```pycon
>>> from verify import C, errors
>>> A, B = C(4, 6, 8, 10, 12), C(6, 9, 12)
>>> errors(A, B, C(6)) == C(6, 9)
True
>>> errors(A, B, C(9)) == C()
True
>>> (C(3) * (B - A)).arrows
frozenset({(3, 9)})

```

## When different labels give the same direction

Give each label its own axis. Row 2 spans five axes, so row 3 increases
the rank from five to six. Go back to the end of row 2. Suppose we are
offered $e_9$ and $e_9+e_6$. Both lie outside the span of row 2.
That span already contains their difference $e_6$. Either one
gives us everything new in the row.

This explains the **quotient space** in the proof. Two vectors count
as the same there if their difference lies in the old span. Choose
vectors from the row whose classes form a basis of that row’s image in
the quotient. These vectors cover all the new directions that row can
supply. We keep the original short vectors. In the RH argument each
translate offers a row of forms.

Page 14 gives a rule we can actually run. Project each candidate onto
the space perpendicular to everything we have kept. A zero result means
it is already covered. Otherwise keep the original candidate and update
the span before testing the next one. On distinct coordinate axes this
is the same decision as solving the category equation.

Why keep the original vector? Even the projection of $(1,0)$ perpendicular
to $(1,1)$ is $(1/2,-1/2)$. It can introduce denominators. The available
arithmetic estimates cover the original vectors. Each nonzero squared
residual length tells us how much the Gram determinant grows. Section 9.1
uses an average overlap to find a useful row.

## Why keep the repeated entries?

Page 3 shifts six sieve sites around a circle of 150 positions. Each
step adds 30, which preserves divisibility by 2, 3 and 5. The five rows
contribute 6, 6, 5, 4 and 4 new sites. That makes **25 distinct sites
in 30 entries**.

Give each entry its own coordinate. For every site put a 1 wherever
it occurs and zeros elsewhere. Site 5 occurs twice, so its vector has
squared length two. Different sites use disjoint entries. This gives
twenty perpendicular vectors of squared length one and five more of
squared length two. Their squared volume is $1^{20}2^5=32$.

We could already measure that volume with five ambient directions
missing. The next question is what happens when the coordinates have
denominators.

## Two vectors in three dimensions

The sites 27 and 75 each occur once. Call their unit vectors $u$ and
$v$. Deliberately introduce fractions. Using just these two axes and
one unused axis, we can write the same example in three dimensions.

$$
y_1=(1/2,0,0),\qquad y_2=(1/2,1/3,0).
$$

Both vectors lie in the same coordinate plane. They form a parallelogram
with base $1/2$ and height $1/3$, so its area is $1/6$.

The **Gram matrix** is a table of dot products. Entry $(i,j)$ is the
dot product of vectors $i$ and $j$. For these two vectors its determinant
is the square of the area, $1/36$. The logarithm of this determinant is negative.

**How much does the second vector cost?** Start with the integer grid
$L$. Adding $y_1$ gives a larger grid $E'$ with two classes modulo $L$.
Adding $y_2$ gives $F'$. The second vector alone has denominator six.
But $y_2-y_1=v/3$, so only three classes are needed over $E'$. The
category expression for the two paths is

```text
C(L) * C(E') * C(F') + C(L) * C(F')
```

The first path enlarges the grid in two steps. The second does it in one.
The actual inclusions in the paper show that both ways give the same
map. Counting classes gives $2\cdot3=6$. The drawing by itself cannot
tell us the index. Changing thirds to fifths leaves the same arrows
and raises the index to ten.

Now clear the denominators. The vectors $2y_1$ and $3(y_2-y_1)$ are the two
unit coordinate vectors in the plane. The change multiplies the area by
$6$, so it multiplies the Gram determinant by $6^2$. Taking logarithms gives

$$
\log(1/36)+2\log 6=0.
$$

This explains both the factor **two** and the role of the selected rank.
We squared the area, and we measured it entirely in the plane. We never
needed a third vector.

## What changes in the arithmetic setting?

The paper measures the selected vectors after mapping them into an inner
product space. For this calculation it uses the **trivial twist**, which
multiplies by the constant character $1$. This choice is allowed at every
prime. The map is injective on the span of the chosen vectors, so their
images remain independent and the Gram determinant is nonzero.

Write $V$ for an upper bound on the logarithm of the squared volume, and
$\delta$ for the allowed logarithmic cost of clearing denominators. Set
$W=V+2\delta$. In the grid example we could take $V=\log(1/36)$ and
$\delta=\log 6$.

In the paper, denominators are handled one prime at a time. Each inner
product has two inputs. The proof clears denominators in both, using one
embedding for the second input and its complex conjugate for the first.
Both use the same cost limit at that prime. Summed over the primes,
the two costs together are at most $2\delta$.

Section 3 bounds the absolute value of the determinant after **every**
field automorphism of the complex numbers. A transcendental number
could be moved to arbitrarily large multiples of itself. This uniform
bound therefore forces the determinant to be algebraic. The
**product formula** says that the logarithms of the absolute values of a
nonzero algebraic number, with the usual weights, sum to zero over all
places. Here the complex estimates contribute at most $V$ after averaging,
and the prime estimates contribute at most $2\delta$. Hence
$0\le V+2\delta=W$.

## What does the sieve have to do with the prime sum?

The same equation from row 3 appears in the prime sum on pages 16–17.
The roles of the sets change. The row now consists of residue classes,
and the set of places with a special weight stays fixed. The root is
the part of the row that keeps the default weight.

For instance, take the three classes 1, 4 and 7 modulo 9. Give 2 and 8
a special weight. Multiplication by $-7$ sends the three classes to
2, 8 and 5. The category equation leaves **5** with the default weight.
The other two entries get the special weight. With the cutoffs 5 and 10
in the example, those two contributions vanish. The one left over gives
$1/7-1/10=3/70$ before multiplication by the prime weight.

This calculation explains the correction term. Start by counting every
place at its default weight and add the difference only on the hits.
The hits occur in a specific residue class. Summing and subtracting the
expected value gives precisely the remainder bounded in Section 4.
That bound is the input to the next analytic step of the RH proof.

## The cancellation in one line

Theorems A and B of the existing argument supply enough short vectors
and control the cost of clearing denominators. The logarithm of each
squared length is at most $H-r+E$, where $E$ is the error allowed per
vector. Hadamard’s inequality bounds the volume by the product of the
lengths. Taking logarithms turns that product into a sum, so we can take
$V=M(H-r+E)$ for the squared volume.

Theorem C supplies the lower bound $D(H-3E)\le W$. It still uses a
completion to a basis of the whole space. The new determinant calculation
uses only the selected vectors. Putting the bounds together gives

$$
H-3E\ \le\ \frac{W}{D}\ \le\ \frac{W}{M}\ \le\ H-r+E+\frac{2\delta}{M}.
$$

The middle step uses $0\lt M\le D$ and $W\ge0$. If $W$ were negative,
the inequality would go the other way when $M\lt D$. For example,
$-6/3=-2$ is greater than $-6/2=-3$.

Subtract $H$ from both ends and rearrange. The result is

$$
r\le 4E+\frac{2\delta}{M}.
$$

We never needed to know the size or sign of $H$. Section 4 inserts the
existing rank and index estimates. They give $124E$ in the readable Lean
edition and $64E$ in the compact edition. The target is $E\log b$,
where $b$ is a scale parameter with $\log b\ge128$. Both constants
are smaller than $128$, so either estimate suffices.

## What the optional improvements do

- **Completion cost.** If the lower bound allows a cost $K$ for each of the
  $D-M$ missing directions, divide that cost by $D$ in the first step of
  the comparison. The extra term is $(D-M)K/D$. Section 5 shows this is
  sharp under the stated inequalities.
- **Selection.** Sections 6–7 keep track of the cost left unused when
  selection stops. Under the stronger selection hypotheses,
  $\delta\le6ME$. Substitution gives $r\le4E+12E=16E$.

The paper simplifies one part of the shortened Alpöge–Claude argument.
It relies on Theorem C and other arithmetic results and gives no independent
proof of the Riemann hypothesis.

## From the paper to Lean

The [proof guide](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/PROOFS.md) collects both comparisons line by line,
the exact assumptions and the locations of the original declarations.
The paper gives the mathematical definitions. You can read the proof
without installing Lean or obtaining the sources of the arithmetic development.

| Question | Where to look |
| --- | --- |
| Why does the corrected bound have the right sign? | [Readable proof on the selected span](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/SpanFloor.lean) and [compact determinant proof](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/CompactFloor.lean) |
| Can compact prime charges be negative? | [CompactBudget.lean](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/CompactBudget.lean) proves that each prime charge is nonnegative when twist one has level norm one. Charges at nonprimes may be set to zero. |
| How does the main height cancel? | [SelectedRank.lean](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/SelectedRank.lean), especially `completion` at $K=0$ |
| How do the two editions reach the target? | [ReadableBound.lean](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/ReadableBound.lean), [CompactBound.lean](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/CompactBound.lean) and [Bounds.lean](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/Bounds.lean) |
| Can the completion cost be improved from these inputs alone? | [Sharpness.lean](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/Sharpness.lean) |
| Which assumptions remain? | [Verification scope](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/README.md#what-the-proof-checks-cover) and [full upstream checks](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/README.md#full-upstream-checks) |

[Sieve.lean](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/Sieve.lean) proves the set equation and the
weighted coset identity. The paper derives the residue criterion and
the centered remainder. The [59 short axiom reports](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/results/lean.txt)
cover 13 default declarations and 46 reports from three reduced replays.
The extra declaration since the snapshot in §8.1 is the
[zero-cost corollary](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/Sharpness.lean#L10).
It gives the selected-rank claim its own name, separate from the
[general completion bound](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/proofs/SelectedRank.lean).
Page 13 describes the [v1 journal replay](https://certxiv.org/objects/verifications/job-cbaf8588b021/A7BRJZXH3IQZGY2TYJHHPKS5Z2/report.json).
The reduced checks and full builds are separate from the journal replays.

### Full upstream builds

The [full results](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/PROOFS.md#full-checks-at-the-cited-upstream-revision)
distinguish three successful tests. Both replacements built through
`Main`. The revised readable proof removed seven sign lemmas after the
trivial twist check was fixed. The separate Poincaré application used
unmodified readable dependencies. The [build records](https://github.com/kummahiih/grh-lean-selected-rank/blob/88e13c0cb40978f302c156e7c3e4bb2a5b9607fe/results/full.txt)
identify the exact versions and axiom lists.

## Reproduce the examples and the PDF

Run the following from the directory containing the paper. The [calculation script](verify.py)
uses the standard library of Python 3.10 or later. It checks the sieve
equation, five shifts, inclusion triangle, plane example and finite sets of
scalar and selection cases, as well as 1,620 residue coefficients. The general proofs are in the paper.

```bash
python3 -I -S -B verify.py | diff -u expected-output.txt -
```

A successful comparison prints nothing. To rebuild the PDF in a separate
directory, run these commands from the same directory with pdfLaTeX
installed. The source includes the typeset references.

```bash
out=$(mktemp -d)
pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" selected-rank.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" selected-rank.tex
echo "$out/selected-rank.pdf"
```

All files for the paper are in this directory, including the
[expected output](expected-output.txt). ChatGPT and Codex assisted with the
mathematics, writing, proofs and checks.
