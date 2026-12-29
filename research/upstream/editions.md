# The two final comparisons, line by line

[Selected-rank argument](../../doc/gram-floor.md) · [Relative selection](../../doc/shared-obstructions.md#4-selection-with-relative-costs)

Both editions use [the same upstream commit](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
The [verification project](selected-replay.md#full-checks-in-the-verification-project)
built each replacement through `Main` and checked the optional readable
selection proof separately.

## Dictionary

Use $B=\log b$, $\eta=b^{-2}$, $E_0=faB^3$, $E=BE_0$ and $q=H-r+E$.
In each column $r$ denotes the weighted remainder, unrelated to the
source code's rank parameter `Data.r`. Write $M$ for the number of
selected forms, $D$ for the target dimension and $d=D-M$.
The letter `n` inside either `star_inequality` means $M$.

| Quantity | Readable | Compact |
| --- | --- | --- |
| $D$ | `targetDim` | `rowDim` |
| $E_0$ | `errorUnit` | `budget` |
| $H$ | `mainAmount` | `mainHeight` |
| $r$ | `m * totalRemainder` | `m * remainder` |
| $V$ chosen here | `n * logNormSq` | `n * h` |
| $BE$ | `f * a * logB ^ 5` | `logB ^ 2 * budget` |

The two applications have the same scalar form. Each uses its own data.
In the [readable definitions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L214-L264)
$a=xb$ and the same weight enters both terms of `directionAmount`.
In the [compact definitions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L100-L151)
$a$ is rounded up. The jet in `dirCost` uses the rounded weight plus
the half-gap and the prime sum uses the nominal weight.
Compare the [readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L59-L73) and
[compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L30-L42) remainders.

## Minimal change to the readable proof

| [MainInequality.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L156) | Existing step | Replacement |
| --- | --- | --- |
| 91–101 | B gives positive dimension, few translates and nearly full span. A(a) supplies short integral generators. | Keep both. |
| 102–113 | Extract a basis from the union of short images. | Keep $M\le D$ and $M\ge(1-4\eta)D$. |
| 114–119 | Hadamard gives `h_cov` at every automorphism. | Keep $V=Mq$. |
| 120–129 | A(b) charges twice the ramified dimension times $E_0$ per translate. | Keep $\delta=10D\log(1+2b^2)E_0$. |
| 130–134 | C gives $D(H-3E)\le V+2\delta$. | Keep C. Obtain $0\le V+2\delta$ separately on the same list. |
| 135–141 | Use $H\ge0$ to enlarge $M(H+E)$ to $D(H+E)$ and obtain $Mr\le4DE+2\delta$. | Multiply the two lower bounds by $M/D$ and $d/D$. Their sum gives $Mr\le4ME+2\delta$ after cancellation. |
| 142–156 | Divide using $D\le2M$ and absorb the errors. | Use $D\le2M$ for the index term and $M\gt0$ for division. |

The sign argument in [PrimeSums.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L184-L295)
runs from `lambdaKResidueClass_mul_posPart_le_ite` through `primeSum_le`,
`primeSum_mem_Icc`, `jetSize_sub_primeSum_mem_Icc`, `directionAmount_mem_Icc`
and `le_mainAmount` to `mainAmount_nonneg`. Searching all readable Lean sources
at the pinned revision finds only one explicit use of these seven outside
that file, at line 137 above. Preserve `jetSize_mem_Icc` at lines 231–249.
Its lower bound enters [the size proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean#L314-L323).
The [next comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L50-L60)
still calls `star_inequality` and `totalRemainder_eq`. A name search
cannot detect all implicit dependencies or certify deletion.

## Minimal change to the compact proof

| [Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L121-L145) | Existing step | Replacement |
| --- | --- | --- |
| 121–127 | [A and B together](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L75-L92) give the list, rank, index and $V=Mq$. | Keep all of these, including $\delta\le5D\log(1+b^2)E_0$. |
| 128–131 | [Crude estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L72-L82) bounds $-q$ by $b^2x^{99}$. | Prove $0\le V+2\delta$ for this list. |
| 132–134 | C gives $D(H-3E)\le Dq+d(-q)+2\delta$. | Retain $Mq$ on the right and combine the two lower bounds as above. |
| 135–141 | Use $d\le4\eta D$ to charge $4Dx^{99}$, then round the index. | Use $D\le2M$ and the index allowance directly. |
| 142–145 | Divide by $D$ and cancel $H$. | Divide $Mr\le4ME+2\delta$ by $M\gt0$. |

The only explicit proof use of `abs_mainHeight_add_remainder_le` found
in the compact Lean sources is line 129 above.
The [next comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L147-L167) still uses `remainder_eq`
and `star_inequality`.

In both editions, $B\ge124$ suffices for the displayed estimates.
This follows with room to spare from the
[readable](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L56-L84) and
[compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L12-L30) scales. In particular
$4\eta\le1/2$ and $\log(1+b^2)\le\log(1+2b^2)\le3B$.
Thus $r\le124E$ in the readable proof and $r\le64E$ in the compact
proof, both at most $BE$. No improvement to A, B or C is required.

## Why the same index works

- In the [readable index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L144-L164)
  each matrix serves all allowed twists at its place. An exponent
  $a_\ell$ costs $a_\ell\log\ell$. The
  [trivial twist](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean#L59-L72) has
  [modulus norm one](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean#L281).
  The [target lattice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L50-L116)
  provides injectivity and the integral pairing. Apply
  [the determinant bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L444-L463)
  with this twist, scalar one and no auxiliary vectors. Identify
  the resulting list indexed by the disjoint union with the empty
  set with the original list. Use the
  [conjugate bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L280-L309)
  and [the product formula](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L189-L230).
- The [compact index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L128-L132)
  already uses logarithmic units and permits a separate matrix
  for each twist. The [empty modulus](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/LValueRatio.lean#L34-L44)
  has [norm one](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L194-L201).
  The [map on rows](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean#L25-L30) restricts an
  [injective chain](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/ChainNorms.lean#L49-L55).
  Restrict the domain of [`one_determinant`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L124-L149)
  to the selected span, with both twists trivial, scalar one,
  zero scalar height and zero auxiliary count. The list is now a
  basis and the volume ratio is one. Use the
  [pairing and conjugate bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/CuspForms/LevelForms.lean#L175-L233),
  [trivial stabilisers](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L47-L58) and
  [`HeightLe.nonneg`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L62-L77).

In each case the two matrices are taken at $j$ and $j\circ c$ for
complex conjugation $c$. They act on the two arguments of a single
pairing. At infinity the arguments use $c\sigma c$ and $\sigma$.
One needs the uniform estimates in the definitions. Restricting
the domain gives no comparison for the nontrivial volume ratios
in [readable C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L208-L248)
or [compact C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L34-L71).

## Optional estimates inside the selection proofs

Here $n$ denotes the **full source dimension**. These arguments
go inside A or B and do not follow from their exported estimates alone.

**Readable.** In [the one-translate proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L342-L379)
retain $nE_0$ before the dimension comparison at line 353. Apply the
same union argument. In [the count](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L417-L441)
retain `h_count` before weakening the logarithm. With $k$ translates
this already gives

```math
\delta\le knE_0\le \frac52(1+\log(b^2/2))DE_0\le6ME
```

for $B\ge4$, since $5B+5/2\le6B(1-4\eta)$.
The original estimate of the rank after restriction still applies.

One can also recover a reserve along the
[readable iteration](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L404-L519).
For the full-image deficit $t$ set
$F(t)=(5D/2)\int_0^t du/\max(2\eta D,u)$.
An active step at $t\gt2\eta D$ gains at least $2nt/(5D)$,
so $F$ drops by at least $n$. After $k$ steps, $kn+F(t)\le F(D)$.
The deficit $d$ after restriction satisfies $d\le t+kn\eta^4$
by the same codimension estimate as lines 426–441 of the count.
As $F$ has Lipschitz constant $5/(4\eta)$, this gives
$(1-5\eta^3/4)kn+F(d)\le F(D)$.
Concavity yields $kn\le MF(D)/(D(1-5\eta^3/4))$, again at most
$6MB$ for $B\ge4$. For example, $5\eta^3/4\le4\eta$ and
$F(D)/D\le5B+5/2$.

**Compact.** In [`exists_few_translates`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L94-L111),
the maximality condition at lines 100–104 already retains

```math
kn+\psi(t)\le\psi(D),\qquad
\psi(t)=5D\log(1+t/(\eta D)).
```

Here $t$ is the deficit for the maps composed with the ramifying
operator. [Enlarging their images](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L170-L178)
and scaling by the nonzero rational of A gives $d\le t$.
Thus $\psi(t)\ge\psi(d)\ge(d/D)\psi(D)$ by monotonicity and
concavity. The union bound of [A](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L134-L168)
gives $\delta\le5M\log(1+b^2)E_0$. This last coefficient divided by
$B$ tends to $10$. The retained inequality alone cannot supply
$6ME$, as is seen by setting $t=d=0$ in that inequality.

## A sharper count for fixed source dimension

For both editions one can instead select translates anew.
Assume $B\ge2$ and $D,n\gt0$. Put $s=2\eta D$.
Start at deficit $t=D$. Whenever $t\gt2s$, the gain $g$ of some
normalized ramified image satisfies

```math
g\ge\frac{n}{2D}(t-s).
```

Indeed the gain is the rank after projection modulo the current
span. [Readable spread](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L332-L340)
gives $n(t/(2D)-3\eta/16)$ before restriction. Restricting the
projected map loses at most $n\eta^4$, and
$3\eta/16+\eta^4\le\eta$. The
[range identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L383-L389)
accounts for normalization.
[Compact spread](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean#L16-L40)
already includes ramification and gives the required bound
before enlarging the image. Select the whole image at each
step. A positive integer gain ensures termination. Take a basis
from the union of short images at the end, exactly as in the
original comparison. The index is at most $knE_0$ for $k$ steps
by the one-translate arguments above.

**Claim.** This family satisfies $\delta\le4ME$ and $r\le12E$.
The number $n$ must be the same at every step of this proof.

**Proof.** Write $u=n/(2D)$ and $L=\log((D-s)/s)=\log(b^2/2-1)\ge2$.
Each step satisfies $t'-s\le(1-u)(t-s)$.
If $u\ge1$ then $k=1$ and the initial gain is at most $D$, so
$ku\le1/(1-2\eta)\lt2\le L$.
For $0\lt u\lt1$, immediately **before** the last step one has
$s\lt t-s\le(1-u)^{k-1}(D-s)$. Consequently

```math
(k-1)(-\log(1-u))\lt L,\qquad
-\log(1-u)=\int_0^u\frac{dv}{1-v}\ge\frac{u}{1-u/2}.
```

The second inequality follows by convexity of the integrand.
Thus $ku\lt L(1-u/2)+u\le L$, including the cost of the last
step. Using $M\ge(1-4\eta)D$ gives

```math
kn\le2DL\le (4B-2\log 2)D\le4BM,
```

because $16B\eta\le32e^{-4}\lt2\log 2$. Multiply by $E_0$ and use
$r\le4E+2\delta/M$. This proves the claim. The estimate concerns
this greedy family. It requires no saving from common denominators
and places no bound on arbitrary choices of translates.

## Stopping earlier with the unrounded completion cost

This variant uses the proofs of C before they invoke near-spanning.
For any independent family with the same index and covolume hypotheses,
write $D(H-A)\le V+2\delta+dK$.

- In [readable C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L218-L248),
  `h_nonneg` gives $A=E+b$ and $K=2x_1^2b^2+b$.
  Its [determinant lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L467-L488)
  requires independence and a basis after completion.
  The rank threshold enters at `mul_completion_cost_le` on line 244.
- In [compact C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L19-L71) keep the output of
  `one_determinant` before `.mono` at line 53. The twist-to-trivial
  volume ratio has height at most $V+2\delta+dK$, with
  $K=x^{99}+x_1^2b^2+4m^2T x^{999}$, where $T$ denotes `Data.t`.
  Indeed, [projection](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MonomialCoefficientVector.lean#L56-L60)
  adds $x^{99}$ to the
  [auxiliary bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeRows.lean#L186-L194), and
  each of the $2m^2$ [squares](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CostOfSquares.lean#L14-L18)
  costs $2T x^{999}$. The near-spanning estimate pays for completion
  in lines 54–55. Instead square the unrounded ratio and multiply by
  the inverse squared ratio of height at most $2D(2E-H)$.
  The product is one, so $0\le 2(V+2\delta+dK)+2D(2E-H)$.
  Thus $A=2E$ with no extra factor on $K$.

Assume $B\ge128$ and the admissible scales above. In both cases
$A\le2E$ and $K\le3x_1^2b^2$. Indeed $f\ge1$, $a\ge xb$,
$x\ge B^{100}$, $x^{10^6}\le x_1$ and $x_1^{10^6}\le b$.
In compact $m^2\le4x$ and
$T$ is [five times the rank](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L80-L85),
so $T\le15x^5$ and $4m^2T x^{999}\le240x^{1005}\le b$.

Set $h=D/(b x_1^2)$ and retain $s=2D/b^2$.
Then $s/h=2x_1^2/b\le1/2$ and $h/D\le1/100$.
At deficits $t\gt h$, a step gaining at least $n(t-s)/(2D)$
at added cost at most $nE_0$ costs at most its gain times

```math
p(t)=\frac{2DE_0}{\max(h-s,t-s)}.
```

This argument allows $n\gt0$ to vary by step. At the original
fixed source dimension use the short images and index bounds above.
For $R(v)=\sum_{j=1}^v p(j)$ a gain $g$ costs at most
$gp(t)\le R(t)-R(t-g)$, even on crossing the threshold.
At termination $d\le h$ and $\delta+R(d)\le R(D)$.
The first $d$ terms have at least the overall mean when $d\gt0$,
so $\delta/M\le R(D)/D$ also holds when $d=0$.
Integrating the nonincreasing price from zero to $D$ gives

```math
\frac{\delta}{M}\le2E_0\left(\frac{h}{h-s}+\log\frac{D-s}{h-s}\right)
\le 2E_0(2+B+2\log x_1+\log 2)\le\frac{21}{10}E.
```

Here $\log x_1\le10^{-6}B$. Weight the unrounded bound by
$M/D$ and $0\le V+2\delta$ by $d/D$. Since $dK/D\le3b$,

```math
r\le E+A+\frac{2\delta}{M}+\frac{dK}{D}
\le 3E+\frac{21}{5}E+3b\le8E,
```

using $E\ge bB^4$. This is a written deduction using the intermediate
bounds. The earlier threshold by itself does not ensure the hypothesis
of either exported `integral_forms_long` statement.
