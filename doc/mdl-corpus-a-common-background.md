# Corpus A common background register (draft)

This register is for all four proof streams. It separates common
imports from actual Section 10 deductions and lane-specific rules.
An admitted result must be declared with its applicable hypotheses;
a lemma name by itself does not discharge a proof or make a cost zero.
These are candidate ID keys for the packet, not a freeze or a score.

| ID | Admitted mathematical content and use | Not supplied by this import |
| --- | --- | --- |
| bg-linear | Finite-dimensional real, complex and field linear algebra: dimension formula for intersections and sums, rank additivity on short exact sequences, Gram determinants, unitary diagonalization for positive Hermitian matrices, orthogonal projections and their norm bound. A01–A02, A05–A06, A09. | Agreement of arbitrary quotient metrics or norm of a specific composite without its typed argument. |
| bg-ideals | Dedekind ring of integers, finite projective modules and pseudo-bases, multiplicative absolute ideal norms (principal norm, inclusion/index), conjugate-pair real/complex place counts, and weights of extensions. A01–A02 and A09. | The normalized degree formula, its invariance, the Images/Index comparison or attained maxima. |
| bg-log-order | Elementary logarithm, exponential, positive products and real order, the weighted-mean sandwich, finite maxima and the elementary order properties of disjoint intervals covering the line. A01–A08. | Strict threshold existence, semistable quotient chains or their uniqueness. |
| bg-convex | Chord inequality for a concave function, finite convex hulls and supporting lines in the plane; piecewise linear interpolation with nonincreasing adjacent slopes is concave. A06–A07 and A10–A11. | The identification of the exposed rightmost vertex with a unique canonical term, or the two strict-corner lemmas needed for recovery. |
| bg-euclid | [Definition 1.2](lattice-conventions-concordance.md) for the rational terminology, and **Appendix A.2 “Notation”, printed p. 247** for general Euclidean lattice, metric dual and covolume only. A01/A08/A09. | Rationality of arbitrary Hermitian or Euclidean metrics; Gaussian or sampling definitions. |
| bg-mod | Definition 9.3, pp. 42–43: primitive sublattice and orthogonal quotient; module ring/action and its rational inner-product convention, Euclidean and module rank and primitive/saturated terms; normalized determinant, its minimum and maximal quotient determinant, and the recursion as a definition of the target chain. A08. | The claimed existence of the destabilizer/chain as an import: the rewrite proves it from 10.7–10.8. No Gaussian assertions. |
| bg-finite | Grayson 1984, §1.3 and Lemma 1.15: within a fixed arithmetic lattice, finitely many sublattices have volume strictly less than any positive bound. Carry the normalization bridge below and specialize to the Hermitian lattice with its finite localization norms. A02, then A04/A06 through A02. | The target Finiteness clause with normalized Arakelov degree for free, or a full new proof in only some lanes without charging it. |

For the number-field action used in A08, let $n=2^k$ and use
$R=\mathbb Z[x]/(x^n+1)$. The polynomial is irreducible over
$\mathbb Q$: after replacing $x$ by $x+1$, reduction modulo two is
$x^n$, while the constant coefficient is two. Apply Eisenstein.
Thus a rational subspace stable under the distinguished action is
stable under the field $\mathbb Q[x]/(x^n+1)$. The field degree is
$n$. The working packets charge this proof once in the common
module-field record used by all four lanes. Rank divisibility
is not an inference from category labels.

## Grayson's volume and Definition 10.4

Use the [primary source, §1.3 and Lemma 1.15](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=10)
(printed pp. 603–604 and 608). Fix field $E$ and a positive rank $g$.
Use the finite place gauges whose unit balls are the localizations
of the algebraic lattice, and at infinity use the given Euclidean or
Hermitian norm. In the field basis of a pseudo-basis of $W$, let its
coefficient ideals be $\mathfrak a_i$ and its place Gram matrices
$H_v$. At finite places the unit-ball measures contribute the
reciprocal of $\prod_i\mathrm{Nm}(\mathfrak a_i)$. At infinity the ratio
of the ball measure to the standard ball for a place is
$(\det H_v)^{-N_v/2}$: diagonalizing the Gram matrix reduces it to
rescaling each positive eigenvalue in one real or two real
directions per coordinate. The measures of the reference balls
are constants only of $E,g$ and the normalization.

Grayson's volume is the inverse of the product of these measures,
up to the harmless fixed Haar normalization. Consequently for
one constant $C_{E,g}\gt 0$ it satisfies

$$
\mathrm{vol}_{\mathrm{Grayson}}(W)
=C_{E,g}\exp(-N\deg W).
$$

Formula (10.2), not an extra convention at one lane, gives the
equality of the nonconstant factors. At a fixed rank,
$\deg W\gt b$ entails
$\mathrm{vol}_{\mathrm{Grayson}}(W)\lt C_{E,g}\exp(-Nb)$.
Apply the stated finiteness import; rank zero contributes only
the zero lattice. The finite set of ranks gives the source's
Finiteness claim. For a weak cutoff take a strictly lower
degree bound first. This bridge belongs next to the import and
A02; if encoded in a common section rather than repeated, charge
it once in each lane using the same ordered records.

A proof lane may replace a shared import by an explicit proof,
but must account for its different dependencies and cannot gain
from treating its replacement as invisible. The candidate
[record policy](mdl-proof-records-draft.md) is not frozen.

## Exact convention check

At fixed field and rank the constants cancel in a volume ratio.
The squared ratio is the ratio of the two supplied
$\exp(-2N\deg W)$ factors. Doubling a coefficient ideal norm
doubles the volume, so it multiplies the squared ratio by four.
Doubling a single Gram determinant multiplies the squared ratio
by two at a real place and four at a complex one.

>>> from lattice_filtration_equations.slope_place_concordance import place_factors
>>> normal = place_factors((1, 1), (1, 2))
>>> ideal = place_factors((1, 1), (1, 2), 2)
>>> real = place_factors((2, 1), (1, 2))
>>> complex_place = place_factors((1, 2), (1, 2))
>>> tuple(int(x / normal) for x in (ideal, real, complex_place))
(4, 2, 4)
>>> place_factors((1, 2), (1, 1)) == complex_place
False

The last check is a deliberately wrong omission of the repeated
complex weight. It changes the supposed factor, not Grayson's
normalization. This finite exact ledger illustrates the formula; it
does not formalize Haar measure or arithmetic-lattice finiteness.

## Initial A01–A03 dependency routing

The baseline record order declares the metric, rank, degree and
extremum vocabulary before the lemmas. Attainment is a separate
proved record downstream of Finiteness and Additivity, so the
earlier definition does not assume the conclusion. The Grayson
import itself can go in the common preamble; the numerical bridge
depends on the pseudo-basis identity and is used in A02, not the
other way around. Images uses the top power of a single map and
its operator-norm bound, not the full filtration theorem. The
10.6 contradiction only needs Images, Index and the extremum
definitions plus their existence. A budget recorded by a cleaned
lane can factor out this dependency once and be reused in 10.7.
Do not duplicate the budget in every proof or charge its machinery
to the original merely because the implementation has it.
