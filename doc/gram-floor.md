# CCXXV — What can the selected forms pay for?

[Relative selection](shared-obstructions.md) · [Frame separation](frame-separation.md) ·
[Involution examples](involution-cost.md) · [Lean scope](../lean/README.md#ccxxv--selected-rank-and-sign-kernels)

A family of independent forms has a Gram determinant of its own,
even when it falls short of a basis. Apply the product formula to
this determinant **before adjoining any auxiliary forms**. Its log
size plus twice the index allowance is nonnegative. This second
lower bound lets us cancel the main height without estimating it.

There is a matching observation on the selection side. The most
expensive directions are the last ones. If we leave some of them
unfilled, the average charge per direction we actually chose is
at most the initial average. Both sides of the comparison can
therefore use the **selected rank**.

These are written deductions for the two editions of the shortened
Alpöge–Claude argument at
[72fead1](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
They use Theorem C, including its arithmetic inputs. The elementary
lower bound alone cannot recover that theorem.

## The corrected Gram determinant

Start with a lattice $L$ whose inner products are integers. Let $Y$
be an independent list of rational vectors, $N$ their integer span
and $G_Y$ their Gram matrix. Set $I=[L+N:L]=[N:N\cap L]$. Passing
from $Y$ to a basis of $N\cap L$ multiplies the Gram determinant by
$I^2$. The new determinant is a positive integer. Thus

```math
I^2\det G_Y\ge 1.
```

In the standard plane, two vectors of respective denominators two
and six share a denominator of two. The second vector adds one
dimension and only a factor three to the index.

```pycon
>>> from fractions import Fraction as Q
>>> from sympy import Matrix
>>> from lattice_filtration_equations.shared_obstructions import extension
>>> rows = [(Q(1, 2), 0), (Q(1, 2), Q(1, 3))]
>>> move = extension(((1, 0), (0, 1)), rows[:1], rows[1:])
>>> print(move.equation())
C(L) * C(E) * C(F) + C(L) * C(F)
>>> move.gain, move.before.index, move.index, move.after.index
(1, 2, 3, 6)
>>> Y = Matrix(rows)
>>> det = (Y * Y.T).det()
>>> det, move.after.index**2 * det
(1/36, 1)

```

The inclusion triangle checks the two paths as typed maps. The
determinant calculation explains the square on the index. Replacing
it by the first power would fail already here. The inequality uses
the integral metric on $L$. In rank one, with a generator of
squared length $1/2$, the assertion fails even at index one.

### The untwisted family

Let $y$ be an independent family of $M$ target forms and $V$ a
uniform upper bound on the logarithm of the **squared** covolume of
its untwisted lifts at every conjugate. Let $\delta$ certify the
index in the sense of the edition in use. Suppose the trivial
twist is allowed at every prime and its lift is injective on the
span of $y$. With the integral pairing and conjugate bounds of
the corresponding edition,

```math
0\le V+2\delta.
```

**Proof.** Write $z$ for the determinant of the Gram matrix of
$\Theta_1 y$. Independence and injectivity give $z\ne0$. At an
embedding $\iota$ above $\ell$ take a carrier $u$ for the trivial
twist, and a carrier $u'$ at the conjugate embedding
$\bar\iota=\iota\circ\mathrm{conj}$ for the same twist. Write
$e_\ell$ for the allowance in log units, so the two determinant
norms are at least $\exp(-e_\ell)$ at their respective embeddings.
The cross Gram matrix of the two carried lists has integral entries
at $\iota$. Its determinant gives

```math
\lVert\bar\iota(\det u')\rVert\cdot
\lVert\iota(z)\rVert\cdot
\lVert\iota(\det u)\rVert\le1,
\qquad \lVert\iota(z)\rVert\le \exp(2e_\ell).
```

At infinity, an automorphism $\sigma$ need not commute with complex
conjugation. Pair the coordinate lists for
$\mathrm{conj}\circ\sigma\circ\mathrm{conj}$ and $\sigma$.
Cauchy–Schwarz on their exterior products gives
$|\sigma(z)|\le\exp V$. The product formula in the upstream height
lemmas now gives the asserted lower bound. This uses the uniform
bounds over embeddings, without presupposing that every vector
has rational coordinates.

**Readable edition.** The
[empty modulus](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean#L59-L72)
has [norm one](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean#L281).
The [target lattice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L61-L83)
supplies the pairing and the [lift is injective](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L111-L116).
Use [`heightLe_pow_mul_det_gram`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L444-L463)
with constant twist and scalar one and an empty auxiliary family.
Here $e_\ell$ is the valuation allowance times $\log\ell$.
Apply [the conjugate estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L294-L309)
and [`neg_le_of_norm_map_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L223-L231).
This use of the height lemma needs no spanning hypothesis.

**Compact edition.** The [modulus is empty](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/LValueRatio.lean#L34-L44)
and [its norm](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L195) is the empty product.
The [lift](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean#L25-L30) is a restriction of an
[injective map](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/ChainNorms.lean#L53-L55).
The [index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L128-L132) uses log units
directly and allows carriers depending on the twist. Restrict the
source of [`one_determinant`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L124-L149)
to the span of $y$, so the family is a basis there. Take both twists
equal to one, scalar one, zero scalar height and zero auxiliary
vectors. Use the same [integral pairing](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L47-L58).
The volume ratio on this span is one, so
[`HeightLe.nonneg`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L62-L77) applies.
The restriction would require new information for a **nontrivial**
twist, whose volume ratio on the span need not agree with the
full-space ratio.

## Keep the unspent reserve

Let $D$ be the target dimension, $d=D-M$ the final deficit, and
$p(t)$ a nonnegative nonincreasing price at deficit $t$. Write
$R(d)=\sum_{t=1}^d p(t)$. The
[selection proof](shared-obstructions.md#4-selection-with-relative-costs)
starts with zero cost. A gain of $g$ at deficit $t$ costs at most
$gp(t)\le R(t)-R(t-g)$. For any price bound $J$,

```math
\delta+R(d)\le R(D),\qquad R(D)\le DJ
\quad\Longrightarrow\quad \delta\le MJ.
```

Indeed if $p(d)\le J$, the tail after $d$ costs at most $MJ$.
If $p(d)\gt J$, the first $d$ prices total at least $dJ$.
For $d=0$ the conclusion is immediate. Equivalently, concavity
gives $D R(d)\ge d R(D)$. This applies at every intermediate rank.
No property of a worst-case index as a set function is required.

In the notation of [CCXXIV §5](shared-obstructions.md#5-the-shortened-argument)
put $B=\log b$, $\eta=b^{-2}$, $E_0=faB^3$, $E=BE_0$ and
$s=2\eta D$. The one-translate inputs give, at deficits $t\gt2s$,
gain at least $n(t-s)/(2D)$ for a block costing at most $nE_0$,
with $n$ the full source dimension. Therefore use

```math
p(t)=\frac{2DE_0}{\max(s,t-s)},\qquad
R(D)\le 2DE_0\left(2+\log\frac{1-2\eta}{2\eta}\right)\le6DE.
```

The first bound integrates this decreasing function from zero to
$D$. The logarithm is at most $2B$, and $B\ge2$ suffices for the
last inequality. The constant price below $2s$ pays for a final
step going past the threshold. Thus **the same family** satisfies
$M\ge(1-4\eta)D$ and $\delta\le6ME$. No saving from shared
denominators enters this argument.

### Which version of A and B is used?

For the [readable spread theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L332-L340)
let $U$ be the current span. Restrict the map to the ramified
source **after** composing with projection modulo $U$. Its kernel
is contained in the full inverse image of $U$. Therefore its rank
is at least

```math
n(1-b^{-8}) - n\left(1-\frac{t}{2D}+\frac{3\eta}{16}\right)
\ge n\left(\frac{t}{2D}-\eta\right).
```

The [range identity and dimension comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L382-L441)
and [A(a)](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L249-L261)
let us choose a quotient basis among actual short images.
An arbitrary basis of the quotient need not have short lifts.
Keep the [one-translate carrier](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L342-L369)
at full source charge $nE_0$. With zero correction it extends the
old carrier by a block diagonal. This is the entire use of A(b).

The two occurrences of $n$ cancel. The application can skip
`finrank_sourceForm_le_two_mul`, `indexLe_normalizedPoincare` for
a union and the translate count and summed restriction loss in
`enough_forms`. It also skips the later
[basis extraction and sorting by translate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L131).
This replaces those uses. A result about a selected list alone
does not imply the original theorem about **every** list in a union.

[Compact spread](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean#L16-L40)
already includes ramification. The composite image sits inside
the normalized ramified image, which suffices for the rank bound.
Use [short_forms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L134-L168)
on one translate and extend separately for each allowed twist.
One can also keep the chosen set of translates and use the union
bound at the end. [Choosing the quotient basis](shared-obstructions.md#what-changes-in-the-proof)
then replaces `exists_family_covolumeSq_le` as a separate step.
The choice of short vectors and Hadamard's inequality remain.

## Cancel at the selected rank

Write $H$ for the main height and $r=m\cdot\mathrm{rem}$ for the
weighted remainder. Suppose $0\lt M\le D$ and

```math
V\le M(H-r+E),\qquad
D(H-A)\le V+2\delta,\qquad
0\le V+2\delta.
```

**Proposition.** If $\delta\le MJ$, then $r\le E+A+2J$.

**Proof.** For $H-A\ge0$ the second bound gives
$M(H-A)\le V+2\delta$. For $H-A\lt0$ the third gives the same
conclusion. Substituting the first bound cancels $MH$ and gives
$M(r-E-A)\le2\delta$. Divide by $M$.

In both [readable Theorem C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L208-L217)
and [compact Theorem C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L60-L71)
take $A=3E$. The near-spanning condition is still needed to invoke
these statements. Since $D\gt0$ and $4\eta\lt1$, it also gives
$M\gt0$. Hadamard gives the first bound from Theorem A's shortness
at every conjugate. With $J=6E$ and $B\ge18$ the result is

```math
m\cdot\mathrm{rem}\le16E\le faB^5.
```

**Why the third bound matters.** For any integer $M\ge1$ put
$D=M+1$, $A=E=\delta=0$, $H=-Mu$ and $r=u$ with $u\gt0$.
Taking $V=-M(M+1)u$ makes the first two inequalities equalities.
The conclusion fails even as $M/D$ tends to one. This is a
counterexample to a scalar inference. The product formula excludes
these numbers for the actual family.

### Which estimates disappear?

- The [readable comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L130-L156)
  uses `mainAmount_nonneg` and $D\le2M$. Following the explicit
  references back through [the bounds on the main term](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L251-L295)
  and [the prime-sum bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L184-L229)
  removes seven lemmas from this route. They are
  `mainAmount_nonneg`, `le_mainAmount`, `directionAmount_mem_Icc`,
  `jetSize_sub_primeSum_mem_Icc`, `primeSum_mem_Icc`, `primeSum_le`
  and `lambdaKResidueClass_mul_posPart_le_ite`. Keep the intervening
  `jetSize_mem_Icc`, whose lower bound is used in
  [the size proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L314-L323).
- The [compact comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L121-L145) estimates the
  negative shortness exponent on the missing directions. It can
  skip [`abs_mainHeight_add_remainder_le`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L72-L82),
  including the absolute remainder estimate. Compact already has a
  [logarithmic selection proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L94-L112).
  Replacing it solely to change constants has little appeal. The gain
  here is a common comparison with fewer arithmetic hypotheses.
- Both routes add an application of the product formula on the
  selected span. Neither drops the identity expressing the remainder
  in prime sums, the near-spanning input to the published Theorem C,
  nor the height estimate for the actual nontrivial twists. Removing
  a dependency from this argument does not assert a reduction in
  compiled code size.

## Paying directly for missing directions

One can also keep the completion term inside the proof of Theorem C.
Suppose the cost per auxiliary form is bounded by $K\ge0$. Replace
the second bound in the proposition by

```math
D(H-A)\le V+2\delta+dK.
```

**Sharp bound.** For $0\lt M\le D$ put $W=V+2\delta\ge0$. Compare
the two denominators before adding the completion cost.

```math
H-A\le\frac{W}{D}+\frac{dK}{D}
\le\frac{W}{M}+\frac{dK}{D}
\le H-r+E+\frac{2\delta}{M}+\frac{dK}{D}.
```

This works even for signed $K$. Equivalently weight the completed
bound by $M/D$ and $0\le W$ by $d/D$. The best uniform test for
$r\le E+A+L$ from these scalar assumptions is

```math
2D\delta+MdK\le MDL.
```

Indeed $V=-2\delta$, $H=A+dK/D$, $r=H+E+2\delta/M$ give equality
throughout the comparison. This says nothing about attainability by
the arithmetic families. See the [paper](../paper/selected-rank/README.md),
[the two stopping rules](../research/upstream/editions.md#stopping-earlier-with-the-unrounded-completion-cost)
and [Lean checks](../research/upstream/selected-replay.md).

**Earlier sufficient test.** For $K\ge0$ the original two cases
give $M(r-E-A)\le2\delta+dK$. To prove
$r\le E+A+L$ with a chosen extra allowance $L$, it suffices to have

```math
2\delta+d(K+L)\le DL.
```

Indeed the right side after subtracting $dL$ is $ML$. If $K\gt0$,
$D\gt0$ and $\delta\ge0$, this test itself excludes $M=0$.
It lets a selection rule weigh another index payment against the
cost of leaving the corresponding directions for the auxiliary
family.

**The two costs before rounding.** The
[readable proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L219-L248)
gives $A=b+E$ and $K=2x_1^2 b^2+b$ in `h_nonneg`.
The first use of the near-spanning bound there is
`mul_completion_cost_le`, after this inequality.

The [compact proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L19-L71)
gives $A=2E$ and

```math
K=x^{99}+x_1^2 b^2+4m^2 t x^{999},
```

where $t$ is the upstream rank parameter. The first two terms are
the [projection cost](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MonomialCoefficientVector.lean#L56-L60)
and the [auxiliary size](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeRows.lean#L186-L194).
The scalar costs $2m^2$ [squares](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CostOfSquares.lean#L14-L18),
each charging $2t x^{999}$. Keep the factor $d$ multiplying this
sum in `one_determinant` before the final monotonicity step in
`heightLe_volume_rows`. Squaring the resulting ratio and multiplying
by the inverse squared ratio doubles the entire inequality, so
division by two leaves the displayed $K$.

**How the reserve can pay.** At the original stopping point
$d\le2s$, the unused reserve is exactly $R(d)=E_0 b^2 d$.
Consequently $2\delta+2E_0 b^2d\le12DE$.
For $K+12E\le2E_0 b^2$ this gives the terminal test with $L=12E$.
Both costs meet this condition under the [admissible scales](index-allowance.md#a-uniform-allowance-for-one-translate).
Indeed $K\le b^3/4$ by the compact comparison at line 55 above,
and for the readable cost by $x_1^{10^6}\le b$ and $B\ge18$.
Also $E_0\ge b$ and $12B\le b^2$. Thus $A\le2E$ gives $r\le15E$.
This variant replaces the separate rounding
of the completion cost. It requires the intermediate inequalities
in the two proofs and does not follow from the published statements
of Theorem C alone.

## Rounding and the determinant are different charges

The following optional change is independent of the selected-rank
argument. In readable [A](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L39-L95)
take the explicit $L_p=\mathrm{allowedLoss}(p)$ throughout, in
place of choosing `divisibilityError` by existence. Put $G_p$
equal to `gain` and let $q_p$ be the exponent of $p$ in the rational
normalization. Keep the same rounding convention. For primes,

```math
L_p-G_p\le q_p=-\lfloor G_p-L_p\rfloor\le 2L_p-G_p.
```

Indeed off the support both quantities vanish. At $N$ we have
$L_N=2mfb\ge1$. At a small nonsplit prime $p\lt x_1\le b\le a$,
[the elementary lower bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/JetExponent.lean#L119-L121)
gives $L_p\ge2fB^2a/p\ge1$. Thus the unit lost to rounding is
already covered by $L_p$. The lower inequality pays for divisibility.
For the upper inequality sum against $\log p$ using
[the existing single sum](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/Estimates.lean#L318-L345).
The normalization adds at most $4E_0-2\sum_p G_p\log p$ to the log
squared norm. The gain cancels in
[the shortness proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L269-L288).
The remaining error is $x^{99}+6E_0\le E$ by the
[scales](index-allowance.md#a-uniform-allowance-for-one-translate).
This removes the separate
[prime count for rounding](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L109-L147).
It would be invalid to assume the same support lower bound for
an arbitrary error supplied by the existential statement.

At the same time keep the **original determinant witnesses** in
[the four local cases](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L407-L480).
The colength exponent $j$ is zero in the first two cases. It is
at most $n\cdot\mathrm{loss}(p)$ at an exceptional small nonsplit
prime and at most $nmfb$ at $N$. Thus $2j\le nL_p$ throughout.
Sum once to obtain a determinant allowance $nE_0/2$. This avoids
the two relaxations `hl.trans h_le`. The basic comparison already
works with $nE_0$, so no [refined prime counts](index-allowance.md#optional-refinement-using-the-degree-and-hecke-estimates)
are necessary. These are sufficient carriers, with no assertion of
minimal index or cancellation between translates.

Compact already rounds in the other direction. Its
[local statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L280-L307)
allows an integer divisibility exponent strictly below
$G_p-L_p+1$, with $G_p=0$ outside the nonsplit set. Taking the
ceiling supplies exactly the negative of
[its normalization exponent](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L142-L168).
There is no rounding sum to remove. The readable real-valued gauge
bound by itself does not license this ceiling.

## The source and the target

For either edition let $B_s$ denote its normalized map from the
ramified source to the target $W$, for $s$ in the finite level group
$G$. At one prime $\ell$ and one embedding $j$, let $\mathcal O$
be the valuation ring in $\mathbb C$. For an allowed twist $\vartheta$
write $L_{j,\vartheta}$ for the inverse image of the integral forms
under $\Theta_\vartheta$.

**Claim.** For the action on the target, at every prime,

```math
B_s=sB_1,\qquad sL_{j,\vartheta}=L_{j,\vartheta}.
```

In the readable edition take $L$ to be the intersection over
[all allowed twists](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L85-L93).
In compact take $L=L_{j,\vartheta}$ for
[each allowed twist separately](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L123-L132).
In either case $sL=L$.

**Proof.** The target is the image of the central idempotent $e_0$
on principal forms. Thus the group preserves it, and the factor
$|G|e_0$ in $B_s$ commutes with $s$. All source maps and the
normalizing scalar are independent of $s$. The readable edition
proves the [translation identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L168-L204)
on the [target forms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean#L285-L296).
For compact, combine the [definition of rows](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodIdempotent.lean#L108-L118),
[centrality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodIdempotent.lean#L164-L166),
[projection](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/BesselGeneric.lean#L30-L33)
and [common normalization](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L114-L141).

Write $\gamma_j(x,\xi)$ for the Weyl gauge of a value $\xi$
at a finite adelic point $x$. Integrality means that the gauge
is at most one at every point. The lift $\Theta_\vartheta$ is
the restriction of a chain that intertwines $s$ with right
translation by an integral element $k=k(\vartheta,s)$. Right
multiplication by $k$ preserves the gauge for a fixed value.
Consequently

```math
\gamma_j(x,(\Theta_\vartheta(sy))(x))
=\gamma_j(x,(\Theta_\vartheta y)(xk))
=\gamma_j(xk,(\Theta_\vartheta y)(xk)).
```

As $xk$ runs over all points this proves the second equality
of the claim. The upstream ingredients are

- Readable [restriction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean#L90-L98),
  [chain equivariance](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/RowChain.lean#L401-L423),
  [integrality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean#L736-L744)
  and [gauge invariance](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean#L128-L141).
- Compact [restriction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean#L25-L27),
  [chain equivariance](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/GradingsOfY.lean#L139-L155),
  [integrality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean#L184-L188)
  and [gauge invariance](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/ClassReps.lean#L33-L39).

The [readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L497-L517)
and [compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MonomialCoefficientVector.lean#L47-L54)
proofs for the good projection already use this gauge step term
by term. The conclusion for $|G|e_0s$ alone would be insufficient,
since $|G|$ need not be a unit at $\ell$.

**Consequence for costs.** The actual source submodule
$B_s^{-1}(L)$ is independent of $s$. For any fixed list of inputs
$\phi_i$, a coefficient row $a$ over $\mathcal O$ works exactly
when $B_1(\sum_i a_i\phi_i)\in L$. Thus the very same matrices
work at the same determinant allowance, including at a closed
endpoint. This proves equality of the one-list costs even after
the required suprema and sums. A [source divisibility certificate](index-allowance.md#transfer-and-summation)
only supplies an upper bound on this cost.

One may also translate an entire family at once. In particular
the cost of two lists $s y,t z$ equals that of $y,s^{-1}t z$.
When $y=z$, repeating one carrier on the block diagonal
pays twice its determinant cost. Paying less requires
information on the joint relations modulo $L$, as in
[frame separation](frame-separation.md).

## What is checked?

- [Local Lean](../lean/LatticeFiltration/GramFloor.lean) checks the
  rational comparison and the two sign tests under explicit assumptions.
  [The executable diagrams](involution-cost.md) compare equal rank
  gains at different marginal costs. They also show that isometry
  and equal canonical ranks can miss a change in the index.
- [The reduced replay](../lean/README.md#ccxxv--selected-rank-and-sign-kernels)
  checks selection and the comparison over the reals. The determinant
  step is checked with four explicit upstream hypotheses.
- The [full checks](../research/upstream/selected-replay.md#full-checks-in-the-verification-project)
  built the readable and compact replacements through `Main`. A separate
  job checked the [Poincaré application](https://github.com/kummahiih/grh-lean-selected-rank/blob/60678d248a979b33d2c01153b40fb407c83b4549/proofs/Poincare.lean)
  with the original readable dependencies. It uses the stronger selection
  estimate. The two replacements retain the original selection bounds.
- The [common-vector argument](frame-separation.md) rules out
  pairwise sharing outside the indicated cosets at each charged
  prime. This is a written deduction. Repeating a list up to a
  character saves its second cost but adds no rank. There is no
  demonstrated saving yet for a productive sequence of actual
  translates. The positive projection correction gives no
  substitute here for either edition's uniform spread estimate.
