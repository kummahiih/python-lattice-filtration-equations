# XL. Shifted maps and the two-step chain bound

Give the source lattice Gram diagonal $(1,4)$ and the target
diagonal $(4,16)$. The identity in coordinates stretches all
lengths by $2$. At threshold $t=0$ the source term is its first
line. At the shifted threshold $t-\ln 2$, the target first
line is included, exactly at equality. Without the shift the
target term is zero and the claimed containment is false.

```py
>>> from lattice_filtration_equations.slope_shift_chain import shifted_example, chain_example
>>> r = shifted_example()
>>> int(r.norm_sq), r.shifted_cut, r.unshifted_cut
(4, (0,), ())
>>> r.shifted_zero, r.unshifted_zero
(True, False)

```

## 10.7(c): restrict, project, vanish

In [the pinned paper, printed pp. 56–57](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf),
let $F=M^{\ge t}$, $G=N^{\ge t-c}$ and let $f:M\to N$
have weighted mean log norm at most $c$. If $f=0$ there is
nothing to show. Otherwise consider $h:F\hookrightarrow M\to N\to N/G$.
Restriction to $F$ preserves the domain norm of its vectors, and
quotient projection does not increase the target norm at any place.
If $h\ne0$, its operator norms are bounded by those of $f$, and
its mean log norm is at most $c$. The source minimum is at least
$t$, and the target maximum is strictly less than $t-c$.
Lemma 10.6 gives $h=0$. Thus $f(F)\subseteq G$.

For $t\ge t'$ take the identity with $c=t-t'\ge0$, an admissible
upper bound on its mean log norm. This gives
$M^{\ge t}\subseteq M^{\ge t'}$. For an isometry onto $M$,
use the map and its inverse with $c=0$ to get equality.
These applications require no separate maximization argument.

## 10.7(d): the two directions of the two-step argument

For a saturated chain $0\subsetneq A\subsetneq M$ write
$Q=M/A$ with the quotient metric. The claim is that the
maximum slope of $M$ is at most the larger of the two piece
maxima, and the minimum slope is at least the smaller of
the two piece minima. Longer chains follow by splitting
off the last quotient and inducting on the prefix.
For rank zero, use the empty maximum $-\infty$ and
minimum $+\infty$ as in XXXIX.

**Upper bound.** Take any real $t$ strictly above both piece
maxima. With $F=M^{\ge t}$ the projection $F\to Q$
vanishes by Lemma 10.6 with $c=0$. Thus $F\subseteq A$.
Now the map $F\hookrightarrow A$ is an isometry onto its
image and also vanishes by the same lemma, since
$\mu_{\max}(A)\lt t$. This forces $F=0$. The defining quotient
condition for $F$ then says $\mu_{\max}(M)\lt t$. This holds
for every $t$ strictly above the larger piece maximum, so
the desired weak bound follows. Taking $t$ equal to the
larger maximum would not justify the strict premise.

**Lower bound.** Take $t$ equal to the smaller of the two
piece minima and put $F=M^{\ge t}$ and $T=M/F$. The composite
$A\hookrightarrow M\to T$ has norm at most one at each
place and vanishes by Lemma 10.6. Therefore $A\subseteq F$.
The projection $M\to T$ descends uniquely along $M\to Q$
to a map $g:Q\to T$. This descended map is surjective:
each element of $T$ has a representative in $M$, whose
class in $Q$ maps to it. Its per-place operator norm is
at most one. For each quotient vector, take a shortest
orthogonal representative at that place; applying the
projection to $T$ cannot increase its norm, and its image
depends only on the quotient vector. Equivalently, the
two successive quotient metrics identify
$(M/A)/(F/A)$ isometrically with $M/F$, because minimizing
over the two nested subspaces agrees with minimizing over
$F$. No integral choice of shortest representative is
assumed. Apply 10.6 again, now to $g$, since
$\mu_{\min}(Q)\ge t\gt \mu_{\max}(T)$. The surjective zero
map forces $T=0$, so $F=M$ and $\mu_{\min}(M)\ge t$.

For an exact case with both inequalities strict, the ambient Gram is
$\begin{pmatrix}5&1\cr 1&1\end{pmatrix}$. The integral shear
writes its norm as $4x^2+(x+y)^2$, so the ambient extreme
slopes correspond to squared lengths $1$ and $4$. Choose
$A=\mathbb Z e_1$. Its squared length is $5$; the quotient
has squared length $1-1/5=4/5$. The smaller piece slope is
strictly below the ambient minimum, and the larger piece
slope strictly above its maximum. The principal block $1$
in place of $4/5$ would incorrectly predict equality for
the upper bound. The factorization witness below uses the
nontrivial projection to $Q$ to exercise descent, not the
terminal rank-zero object of the proof.

```py
>>> a, q, induced = chain_example()
>>> int(a), str(q), tuple(map(int, induced[0]))
(5, '4/5', (1,))

```

## What is actually deduced

Let $q:M\to Q$ be a quotient given with an integral right
inverse $s:Q\to M$, as in an adapted basis over $\mathbb Z$,
and let $h:M\to T$ be known. This is a finite typed
certificate; the general quotient argument above does not
require such a section. In the graph the optional factor
proposes the missing arrow:

```
R = O * ((C("Q") * (C("M") + I)) * C("T")) * O
R - (O * ((C("Q") * C("M")) + (C("M") * C("T"))) * O)
```

Its residual has precisely the new edge `Q -> T`.
Evaluate that proposed edge as $h\circ s$. The second
triangle tests $(h\circ s)\circ q=h$. If true, the result is
a genuine descent; if false, the shortcut only exists as a
graph edge. Indeed, if $h$ kills the kernel, then
$x-s(q(x))$ is in that kernel, proving the test.
Conversely a linear map factoring through $q$ kills its
kernel. Since $q$ is surjective, any candidate fitting the
second triangle is unique and hence independent of $s$.
The example checks two different integral sections. A
nonzero kernel action is rejected even though it leads to
exactly the same candidate edge.

Without the category equation, the missing **edge proposal**
and contextual shape check disappear, but the typed
deduction does not: ordinary $h\circ s$ followed by a
single equality check reaches the same result under identical
premises. In this example the latter is shorter, and the graph
additionally requires a rewrite and a residual. The reusable
result is the typed uniqueness-and-validation pattern rather
than an improvement to the metric or slope proof. The
section used to compute a matrix is not the shortest lift
used to prove the norm bound.

## How this fits the slope proof block

| Proof | Shared move | Separate ingredient |
| --- | --- | --- |
| 10.5 Images and Index | Factor a map through a kernel quotient and record its image | The induced norm and the saturation loss |
| 10.6 | Use the nonzero image as a slope witness, then rule it out | A strict target inequality |
| 10.7(a,b,c) | A quotient shortcut vanishes precisely when the image lands in the cut | Score attainment for (a,b), the norm shift for (c) |
| 10.7(d) | Reuse the zero-composite test, then descend across the smaller kernel | Two applications of vanishing; surjectivity in the lower bound |
| 10.11–10.13 | Reuse a strict inequality to exclude a competitor or force a witness | Polygon concavity and attainment, not a zero-map rule |

The alternative score-based route in XXX cannot replace a typed
statement about the image of an arbitrary map. Within the projection
family, the abstract meet/join route used in upstream Lean can replace
repeated canonical zero-map arguments under its rank-modularity and
degree-supermodularity premises. It does not supply the arbitrary-map
norm bound of part (c). The dual quotient isometries of XXXIII
provide a separate way to pass between the upper and lower chain bounds,
if one supplies the reversed dual chain and its quotient isometries.
The paper's direct proof instead uses surjectivity; these arguments
have different dependencies.

## Original and local Lean

The upstream [Hermitian scale proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Filtration/Scale.lean#L134-L192)
applies bounded-norm vanishing directly for the shifted map.
Its flag bound delegates to the [generic interval proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Slope/Scale.lean#L90-L135),
where the two vanishings are order statements using the
canonical projection comparison. The indexed induction handles
longer flags. Local Lean proves descent uniqueness for a
surjection and composes the old slope contradiction with
surjectivity: if each nonzero action would imply the supplied
inconsistent slope ledger, the target is trivial. It does not
construct the descent or verify its metric or slope premises.

Run `python -m lattice_filtration_equations.slope_shift_chain`.

**Python example source:** [`slope_shift_chain.py`](../src/lattice_filtration_equations/slope_shift_chain.py)
