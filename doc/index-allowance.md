# Separate divisibility loss from index cost

[Shared obstructions and selection](shared-obstructions.md) ·
[Earlier overlap audit](overlap-audit.md)

[CCXXV](gram-floor.md#rounding-and-the-determinant-are-different-charges)
gives a shorter route if the goal is to omit a rounding estimate
without improving the prime sums.

The local argument in Theorem A pays for two things. The amount
divided out of a lift depends on how much divisibility survives.
The index measures the determinant needed to move the inputs into
the module where that divisibility holds. Several primes lose
divisibility even though **every integral input already works**.
Their index contribution is zero.

This is a written deduction from the two developments at
[`72fead1`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
The local estimates are upstream. The smaller sums below require
keeping intermediate bounds through the proofs. The modified
statements have no upstream Lean verification here.

## A uniform allowance for one translate

Use the admissible data of the respective edition. Write $n$ for
the dimension of the **full** source, $D$ for the target dimension,
$f$ for the number of infinite places and $m$ for the number of lifts.
Set $B=\log b$, $X=\log x_1$, $E_0=faB^3$ and $E=faB^4$.

**Proposition.** Choose the rational normalization using the
edition's own `allowedLoss`. For any finite set of translates $T$,
any finite family in the union of their normalized images of the
everywhere integral ramified source has logarithmic index at most
$|T|nC$, with the following choices.

```math
C_{\mathrm{full}}=fa(30X+120B)\le150faB,
```

```math
C_{\mathrm{compact}}=fa((256B+4)X+480B)\le740faB^{7/6}.
```

These are upper bounds for the respective `IndexLe` predicates.
They require no sharing between translates. The bound $E$ for the
error in the logarithm of the squared norm stays unchanged.

**Scales.** We use $B\ge2$, $X^6\le B$, $B^{100}\le x$,
$x^{10^6}\le x_1$, $x_1^{10^6}\le b$, $m^2\le4x$ and
$mB\le\log N\le30mB$. See the
[full data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L94-L122)
and [level bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/LevelAndTwists.lean#L233-L238),
and the [compact data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L20-L34)
and [level bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L154-L162).
The lower bound on $B$ follows from the
[full parameter bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Magnitudes.lean#L56-L84)
and the [compact constant](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L12-L30)
in their respective scales. In particular $x\ge8$ and $N\gt x_1$.
The [full long order](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L214-L215)
is $a=xb$. The [compact long order](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L100-L101)
rounds up, so $a\ge xb$ suffices throughout. In the compact edition
we also use $f\le x^{12}$, since its [field estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/Magnitudes.lean#L154-L156)
gives $f\le e^c x^{11} B^{1/5}$ and $10^{12}c\le\log B$.

## Proof at one prime

For each prime $p$ and each place over it, let $j$ be the exponent
in the source determinant certificate, so the determinant divides
$p^j$ in that valuation ring. We bound $j/n$ uniformly. The two
proofs use a set $\Lambda$ of marked places over $p$, with
$|\Lambda|\le f$, exponents $A_w$ summing to at most $fa$ and
$s=\lceil 2mfa/p\rceil$. Each contributing infinite place enters
just one $A_w$, as in the
[full sum](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L300-L305)
and the [compact definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeModularData.lean#L97-L98).

**Full edition.** The [four cases](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L407-L480)
give $j=0$ outside the exceptional small nonsplit primes and $N$.
At $N$ line 468 gives $j/n\le mfb$. At the exceptional primes
$p\lt x_1$ use the [product bound before line 323](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L294-L355).
In the product proof retain `hc` at line 352, before comparing the
sum with `loss`. It gives

```math
\frac jn\le m\sum_{w\in\Lambda}
\left(\frac{12A_w}{mp}+\frac{s}{m^2 f}\right)
\le\frac{14fa}{p}+\frac1m\le\frac{15fa}{p},
```

since $p\lt x_1\le b\le a$. The same witnesses still give the
original gauge bound. In particular the comparison at lines 458–461
and the doubling at lines 471–477 are unnecessary for this index.

**Compact edition.** The [local proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L280-L307)
uses $j=0$ outside the small nonsplit primes satisfying `IsServed`
and the level $N$. The [level certificate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/LiftCharacters.lean#L128-L131)
gives $j/n\le4mfb$ at $N$. For the served primes $p\lt x_1$, use
the [single operator estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/MarkedPrimeType.lean#L12-L18)
in the [product before line 238](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L230-L240).
Here the coefficient includes $B$.

```math
\frac jn\le m\sum_{w\in\Lambda}
\left(\frac{128 A_w B}{mp}+\frac{s}{x^{14}}+x^{40}\right)
\le\frac{fa}{p}\left(128 B+\frac{2m^2 f}{x^{14}}
 +\frac{mp}{a}(x^{-14}+x^{40})\right).
```

The two terms after $128B$ are each at most one. The first is at
most $8/x$. The second is bounded by $4x^{79/2} x_1/b\le1$ using
$x\ge8$, $x^{10^6}\le x_1$ and $x_1^{10^6}\le b$. Thus
$j/n\le (128B+2)fa/p$. The divisibility part at lines 301–303
still uses the same module and the same powers of $p$.

## Transfer and summation

Write $c_p$ for the relevant upper bound on $j/n$ just obtained.
Set it to zero also at nonprimes. Keep both original sums of allowed losses for the size
comparison, [full](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/Estimates.lean#L316-L343) and
[compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L81-L88).
In the full edition,
[`divisibilityError`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L38-L44)
is an unspecified existential choice. Make the
[explicit choice in its existence proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L494-L525)
throughout the normalization and shortness argument. Keep
`allowedLoss` in the gain exponent, and replace only the bound on
the colength by $nc_p$. One cannot infer this sharper bound for
an arbitrary choice from the existential statement alone.

The [full transfer](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L342-L379)
restricts the source certificate and maps it into
`integralVectors` for all allowed twists at once. Use $nc_p$ as
the valuation budget for one translate. The [compact transfer](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L130-L169)
already uses `allowedLoss` explicitly. Its budget is in log units,
so use $|T|nc_p\log p$ after `IndexDvd.sup` for each place and each
allowed twist. In both cases the ramified restriction preserves the
certificate and the scalar bound is independent of every local choice.

For $M=\lfloor x_1\rfloor$, every prime $p\le M$ divides $M!$
with exponent at least $\lfloor M/p\rfloor\ge M/(2p)$. Therefore

```math
\sum_{p\lt x_1}\frac{\log p}{p}
\le\frac{2\log(M!)}{M}\le 2X,
\qquad mfb\log N\le30m^2fbB\le120faB.
```

This gives $\sum_p c_p\log p\le C$ in both editions, proving the
claim. The factorial argument uses no distribution theorem for primes.

## What changes in the comparison

The full [selection proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L417-L441)
already has $|T|n\le5D\log(1+2b^2)$ in `h_few` before it replaces
$n$ by the ramified dimension. Keep $n$ in both estimates and drop
`finrank_sourceForm_le_two_mul` from the index argument. The compact
[selection statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L170-L178)
already keeps $n$. With these original counts the doubled index per
target dimension in Theorem C changes as follows.

| Edition | Previous upper bound | With separate index cost |
| --- | --- | --- |
| [Full](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L119-L132) | $20E_0\log(1+2b^2)$ | $10C_{\mathrm{full}}\log(1+2b^2)$ |
| [Compact](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L121-L145) | $10E_0\log(1+b^2)$ | $10C_{\mathrm{compact}}\log(1+b^2)$ |

The resulting index contributions are $O(faB^2)$ and $O(faB^{13/6})$.
The norm and covolume allowances still have order $faB^4$. Keeping
the smaller index costs adds an estimate for the prime sum. Its use
is to quantify how much weaker a selection bound could be. It does
not by itself shorten the compact proof or establish any common
obstruction for the actual translates.

## Optional refinement using the degree and Hecke estimates

Under the same hypotheses one can remove the logarithms from
the per-translate index allowance. The proposition holds with

```math
C'_{\mathrm{full}}=30fa,\qquad C'_{\mathrm{compact}}=12fa.
```

With the original translate counts this makes the doubled index
per target dimension $O(faB)$ in both editions. The key is to
retain a term bounded by $m/\max(m,p)^2$ in place of $1/p$
until summation. We give the extra steps because the final local
theorems alone do not imply this refinement.

**Degree at the level prime.** In both editions put $K=r+1-m$,
the rank of the source hermitian space, distinct from the dimension
$n$ of the form space. The data above give $r\ge x^5$,
$\sqrt{x}\le m\le 2\sqrt{x}$ and $m=2(\varrho+1)$, so
$K\ge x^5/2\ge m^3$. See the
[full rank](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L199-L200)
and [lift count](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Columns.lean#L891),
and the [compact rank](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L80-L82)
and [lift count](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Trace/GoodIdempotent.lean#L27).

At $N$ retain the determinant exponent $j=(\varrho+2)t$,
where $t$ is the total degree in the last variable across the
source coordinates. The [full proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ColengthAtLevel.lean#L273-L288)
gives $Kt\le nfa$ at line 279. In the
[compact proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/LiftCharacters.lean#L132-L169)
the coordinate totals agree by permutation symmetry at line 162.
Their sum is at most $nfa$ by the
[degree bound at each infinite place](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean#L211-L212)
and the free level dimension formula at line 167 of the compact
proof. Thus both editions can take $c_N=mfa/K$, giving

```math
c_N\log N\le\frac{30m^2faB}{K}
\le\frac{240faB}{x^4}\le fa
```

by $x\ge B^{100}$ and $B\ge 2$.

**The unrounded Hecke term.** At a small prime requiring a marked
set, put $e=\mathrm{o}_0(p)$, the positive order in the upstream
construction, $P=p^e$, $u=\lceil\log_p m\rceil$ and

```math
U_p=\frac{1}{P^{2u}}+\frac{u^2}{KP}.
```

For each marked place $w$, let $L$ be the length of the Frobenius
cycle, called `N` in the Hecke lemmas. The two parity classes have
equal sizes by translation by one. Counting the class inducing $w$
gives $La=2A_w$ in both the
[full cycle](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkOperator.lean#L352-L405)
and the [compact cycle](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/MarkedPrimeType.lean#L19-L67).

In the full proof, use [lines 407–413](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkOperator.lean#L407-L414)
before applying `h_cost`. The [divisor constant](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkOperator.lean#L105-L140)
is $LaU_p$. The cost per dimension of one operator is therefore
at most $6A_w U_p+s/(m^2 f)$. Also $m$ divides $eL$ by
[exceptional orbits](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean#L266-L308)
and the order identity at lines 358–361 of the full cycle.
Since $e$ is odd and $m$ a power of two, $L\ge m$. Thus
$A_w\ge ma/2$ and $\sum_w A_w\le fa$ gives
$|\Lambda|\le2f/m$. Taking the product $m$ times gives

```math
\frac jn\le 6mfaU_p+\frac{2s}{m^2}
\le 6mfaU_p+\frac{6fa}{mp},
```

using $s\le 2mfa/p+1$ and $p\le mfa$.

In the compact proof, apply
[`Columns.hasType_markOperator`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/TwistedHeckeType.lean#L141-L152)
with the same twisting data and keep the two real parameters
$x^{-14}$ and $x^{40}$. The only condition on the third parameter
$z$ in [`HeckeSizes`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/TwistedHecke/Counting.lean#L161-L166)
is $LaU_p\le z$. Take equality. This replaces the last size check
at lines 65–67 of the compact cycle. The operator cost per dimension
is at most $2A_w U_p+s/x^{14}+x^{40}$. The product estimate from
the first proof then gives

```math
\frac jn\le 2mfaU_p+\frac{fa}{p}\left(
\frac8x+4x^{79/2}\frac{x_1}{b}\right)
\le 2mfaU_p+\frac{9fa}{xp}
```

since $b\ge x_1^{10^6}$ and $x_1\ge x^{10^6}$.

**Summation.** Let $c=6$ in the full proof and $c=2$ in the
compact proof. Since $m\ge 2$ and $p^m\ge m$ we have
$1\le u\le m$, so $P^u\ge\max(m,p)$. Also
$cm^3/K\le 96/x^{7/2}\le1/\sqrt{x}$. Both small prime
bounds are therefore covered by

```math
c_p=fa\left(\frac{cm}{\max(m,p)^2}+\frac7{p\sqrt{x}}\right).
```

For every positive integer $v$, the primes in $(v,2v]$ divide
$\binom{2v}{v}\le 4^v$. Hence their logarithms sum to at most
$2v\log 2$. Sum over dyadic intervals up to the power of two $m$
to get $\sum_{p\le m}\log p\le2m\log 2$. On the intervals
$(2^i m,2^{i+1}m]$ use $p^{-2}\le (2^i m)^{-2}$. This gives

```math
\sum_p\frac{m\log p}{\max(m,p)^2}
\le 2\log 2+\sum_{i\ge0}2^{1-i}\log 2=6\log 2.
```

The remaining small prime term costs at most $14faX/\sqrt{x}\le fa$
by the factorial bound and $X\le B$, $x\ge B^{100}$. With the
level prime the total is at most $(6c\log 2+2)fa$, as required
since $\log 2\le3/4$. The transfer and the gauge estimates stay
as before. This argument replaces two rough estimates on local
costs by a degree count and a sum over prime intervals. It uses
no correlation between translates.
