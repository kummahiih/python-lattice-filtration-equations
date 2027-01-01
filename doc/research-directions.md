# Research directions

[README](../README.md) · [Documentation index](../INDEX.md) · [Papers and verification](#papers-and-verification) · [Open questions](#open-questions) · [OpenAI Math](#transferring-results-from-openai-math) · [Connections](#how-the-questions-connect) · [Original entries](#the-readme-record) · [History by date](#history-by-date) · [Chapter index](research-guide.md#chapter-numbers)

## Overarching research question

**Which observations determine a canonical filtration?** A lattice of
domains specifies what we could observe. A cost assigns a number to
each domain, such as log covolume on a subspace or entropy on a set
of positions. With a strictly increasing modular integer rank and
submodular cost on a bounded lattice, a classical theorem gives a
canonical chain as the price per unit of rank varies.

The [general question and proofs](structural-recovery.md) separate
three tasks. Establish the chain, determine which stages the readings
force, and bound the errors that preserve them. Even a single missing
entropy value can leave two different chains possible. What can we
recover when the readings come from sections of a Euclidean lattice?

## From a recovered flag to compression

What can we do with the stages once we know them?
[Chapter CCXXVIII](neural-compression.md) marks a lattice basis by
the channels of a linear layer. The input second moment supplies the
metric. Delete a prefix of channels and refit the retained weights.
If the normalized inverse Gram has condition number at most $K$,
the sharp simultaneous loss factor is $(K+1)^2/4$. Individual
deletion scores give factor $K$. Even exact agreement with the full
Euclidean polygon cannot improve the first worst-case bound.

[Two Walsh blocks](neural-compression.md#what-individual-sensitivities-cannot-see)
have identical individual sensitivities but different joint losses.
The [executable hierarchy](neural-compression.md#test-the-pruning-algorithm)
uses the flag to propose groups and checks their refitted losses before
replacing any segment of the score order. The
[two-pass guard](neural-compression.md#which-improvements-can-coexist)
finds every attainable improvement simultaneously when each rank has
just these two options. The proof uses the fact that both sequences
are nested and the score path always remains available.
See [Can a lattice filtration improve channel pruning?](https://certxiv.org/abs/certxiv:2701.00007v1),
[Theorem 5](https://certxiv.org/pdf/certxiv:2701.00007v1.pdf#page=7) and the [verified Lean project](https://github.com/kummahiih/guarded-lattice-pruning-lean/tree/866414764a239ce77de14ea8d86f237bea8d4f58).

The [slope gap](neural-compression.md#how-much-does-a-slope-gap-buy)
and [output directions](neural-compression.md#what-changes-with-the-output-directions)
matter separately. The [observation test](neural-compression.md#which-observations-suffice)
specifies what the determinants leave out. The same slopes also
[allocate log precision](neural-compression.md#spending-precision-on-lattice-directions)
for an unclipped grid. Which guarantees survive a fixed alphabet?
See the [next questions](continuation-prompt.md#neural-network-compression)
and [related work](../neighbors.md#neural-network-compression).

## Transferring results from OpenAI Math

**Which finite arguments from [OpenAI Math](https://github.com/openai/math)
give general theorems about canonical stages?** The separate
[annotated reading list](openai-math-neighbors.md) traces each candidate
to a specific passage and records what remains to prove.

Start with a fixed Euclidean lattice $M$ and a prime $p$. Shrink $M$
to $pM$ in steps of index $p$. The two endpoints have the same canonical
spans. Along the way a stage can disappear. [Family 389](openai-math-neighbors.md#389-which-stages-survive-every-chain)
suggests indexing all paths by complete flags modulo $p$. An old stage
survives **every** path exactly when its adjacent slope gap exceeds
$\log_2 p$, using log base two of covolume per rank.

[CCXXIX — Arithmetic persistence of canonical lattice filtrations](arithmetic-persistence.md)
proves that the survival probability factors at guaranteed cuts.
Inside a group the flags are independent and uniform, but the order
of their steps is weighted. [Two sharp bounds near the threshold](arithmetic-persistence.md#8-sharp-extrema-over-shapes)
come from a simultaneous integral basis for nearly minimal sections.
In sufficiently high ranks a [volume estimate](arithmetic-persistence.md#7-when-no-block-can-split)
makes the mean-slope upper bound attainable for every set of gaps.
The [modulus certificate](api-examples.md#arithmetic-persistence)
also splits new discovery into smaller projected problems.

[CCXXX — Extremal geometry of arithmetic persistence](extremal-persistence.md)
proves cubic minimality at allowances below $6c_2/(5n-4)$ for largest
rank $n\ge2$ by changing a common primal and dual flag. A cheap
hyperplane beats the proposed simplex threshold already in rank seven.
For sufficiently large ranks and primes the [first transition](extremal-persistence.md#9-solving-the-large-prime-optimization)
is exact. [Compute rational bounds](extremal-persistence.md#10-exact-probability-certificates)
without enumerating complete flags.

**Next question.** For fixed prime, close the logarithmic gap between
the two bounds. Determine which higher sections remain visible after
the full mean has forced early losses. See the [research prompt](continuation-prompt.md#lattice-stages-under-successive-index-changes).

Other starting points include [weighted polynomial evaluation](openai-math-neighbors.md#384-when-do-degree-prefixes-form-the-canonical-flag),
[rank across a cut](openai-math-neighbors.md#382-how-much-rank-crosses-a-cut)
and [observation through noise](openai-math-neighbors.md#119-noise-at-one-tick-and-over-time).
A useful transfer can be a short lemma independent of the manuscript’s
main claim. Record which hypotheses carry over and where the analogy ends.

<a name="next-research-direction"></a>

## From excess entropy to finite price certificates

**The same measurements can force a stage without telling us which
price will expose it.** In [Chapter CCXXVII](forced-stages.md), seven
readings guarantee a particular plane in every compatible lattice.
They leave open whether the filtration visits a line before that plane.
A second example shows that two compatible lattices can require
disjoint ranges of prices for the same stage.

### Papers and verification

Read the four papers in order, or start with the fourth for the
synthesis. Each Lean link opens the exact revision checked by certXiv.

| Question | Published paper | Verification |
| --- | --- | --- |
| What survives a fixed view? | [Coordinate excess entropy and the canonical filtration of a Euclidean lattice](https://certxiv.org/abs/certxiv:2612.00225v2) (v2) | [Lean `f4066069`](https://github.com/kummahiih/coordinate-excess-entropy-lean/tree/f40660697751965c05fb87b21e1d7a5692984894) |
| Which stages must occur? | [Which canonical lattice stages are forced by coordinate observations?](https://certxiv.org/abs/certxiv:2612.00231v1) (v1) | [Lean `19861543`](https://github.com/kummahiih/forced-lattice-stages-lean/tree/19861543b5d62e126016d1eae1be91f22d27f166) |
| Which pairs can occur together? | [When can matroid representations be combined freely?](https://certxiv.org/abs/certxiv:2612.00232v1) (v1) | [Lean `f3bd9178`](https://github.com/kummahiih/matroid-representation-compatibility-lean/tree/f3bd9178f178acb9d3b33167e50b8a9e759ba8e1) |
| How many prices suffice? | [Finite price certificates for canonical lattice stages](https://certxiv.org/abs/certxiv:2612.00235v1) (v1) | [Lean `d81802fc`](https://github.com/kummahiih/lattice-stage-price-certificates-lean/tree/d81802fcf7cdda21e3b9ec4effc7276d638861f3) |

The [publication index](../paper/README.md#sources-and-examples) links the
PDFs, claim evidence and replay reports. The reports identify the Lean
declarations checked under their stated hypotheses. Each paper also
explains which mathematical arguments it supplies in prose. For the
first paper, read v2 on certXiv. The verified commit still bundles v1.
See the [annotated primary sources](../neighbors.md#recovering-a-filtration-from-observations)
for earlier work.

### What the four papers establish

1. **Observation.** In the [persistent coset experiment](#draw-the-coset-once),
   fix the same labeled view at every tick. Its excess entropy is the
   full log index minus the log index on the omitted coordinates.
   In the standard metric the concave envelope of the best values
   at each view size gives the coordinate polygon after reversing
   rank and subtracting from the full log index. It recovers the
   [full polygon](structural-recovery.md#5-when-predictive-information-measures-a-lattice-section)
   exactly when every canonical stage is a coordinate section.
2. **Forcing.** Keep all labeled readings and vary the lattice.
   For each compatible lattice compare the last slope of its section
   on the proposed axes with the first slope of the lattice projected
   onto the remaining axes. The span is forced exactly when the first
   number is strictly smaller in every realization. Combining the
   worst slopes from different lattices can give the wrong answer.
3. **Compatibility.** Over a prime field the two sides give a matroid
   restriction and contraction. [Theorem A](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=3)
   tests whether two representations extend together by intersecting
   sets of certificates computed on the two sides separately.
4. **Prices.** A price rewards each dimension when minimizing log
   covolume minus price times rank. In a given lattice, every price
   strictly between the two slopes singles out the stage. One list
   chosen from the readings and the metric must hit every such open
   interval. [Theorem 1.1](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=2)
   gives the minimum list size. It equals the largest number of
   pairwise disjoint intervals.

A **rectangle** groups left and right choices for which every pairing
is compatible. Describing the full relation and finding prices for
pairs already known to be compatible are different tasks. In the
[worked example](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=22),
the first task needs **81 rectangles**. The second needs **two prices**.
The [general recovery note](structural-recovery.md#prices-for-a-forced-stage)
also explains how far the prices can stay from a tie.

### Open questions

- **Price lists.** The readings determine the order of the finite
  group shared by the two sides of a cut. [Theorem 1.2](https://certxiv.org/pdf/certxiv:2612.00235v1.pdf#page=3)
  bounds the list size by this order alone. For [squarefree orders](forced-stages.md#when-does-the-distinction-matter)
  one price suffices. For other orders, how large can the shortest
  list be?
- **Compatibility.** For a fixed prime field, [Theorem C](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=9)
  gives the sharp worst-case rectangle count at connectivity two.
  What is the corresponding maximum at [connectivity three](https://certxiv.org/pdf/certxiv:2612.00232v1.pdf#page=23)?

[Precise targets for further work](continuation-prompt.md#which-observations-determine-a-canonical-filtration)

### Excess entropy and canonical filtrations of observation lattices

The vectors `(1, 1)` and `(1, −1)` each generate every integer point on
their own line. Together they reach exactly the points whose two
coordinates have the same parity. Where else does that lattice appear?

At the last tick of the [two-input digital filter](block-inverse.md).
Its first output is the half-sum of the inputs. To make that output
an integer, the inputs must have the same parity. The second output
is a quarter of the **previous** input difference. At every earlier
tick the difference must therefore be divisible by four. The
[full sections problem](full-sections.md) and the filter share a
lattice, but the filter also has a clock.

Toss a fair coin once to choose **even** or **odd**. At each tick draw
a fresh pair of bits uniformly from the chosen parity class. A single
pair looks like two independent fair bits. Yet after seeing the first
pair you can predict the parity of every later pair. Tossing the
coin at every tick gives the same one-pair distribution and removes
that one bit of memory.

The two classes are the cosets of the same-parity lattice above,
viewed modulo two.
**How many coordinates must we observe to recover each bit of shared
information? Can the canonical stages tell us which coordinates to keep?**

[Pauli Rikula’s thesis](../neighbors.md#excess-entropy-and-observation-lattices)
calls excess entropy *ylijäämäentropia*. Write $H_n$ for the entropy in
bits of $n$ consecutive observations. Definitions 3.6.6–3.6.7 give

```math
h_\mu=\lim_{n\to\infty} H_n/n,
\qquad E=\lim_{n\to\infty}(H_n-nh_\mu).
```

The entropy rate is the slope of the asymptotic line. When finite,
the excess entropy is its intercept. In the coin example $H_n=n+1$
for $n\ge1$. The first pair gives the parity and one fresh bit.
Every later pair adds one fresh bit.

#### Draw the coset once

Take the [lattice of integer scores](record-torsion.md) $M$ of finite
index in $\mathbb Z^d$. Choose a positive integer $m$ with
$m\mathbb Z^d\subseteq M$. Work in the finite group
$G=(\mathbb Z/m\mathbb Z)^d$ with subgroup $B=M/m\mathbb Z^d$.
Choose one hidden coset uniformly in $Q=G/B$. Conditional on that
choice, draw independently and uniformly from it at every tick.

One observation identifies the coset. Given the coset, there are
$|B|^n$ equally likely blocks of length $n$. The chain rule
therefore gives, for $n\ge1$,

```math
H_n=\log_2|Q|+n\log_2|B|,
\qquad h_\mu=\log_2|B|,
\qquad E=\log_2[\mathbb Z^d:M].
```

For a nonuniform prior the intercept becomes the entropy of the
chosen coset. A prescribed coset gives zero. Resampling the coset
independently at each tick also gives zero. The index alone cannot
specify a process. [Two-part minimum description length (MDL)](../neighbors.md#excess-entropy-and-observation-lattices)
also charges for describing the model if the reader does not know it.

#### Three bits on 37 records

Take three copies of the [16-triple support](record-torsion.md#equal-histograms-can-hide-different-canonical-ranks-on-21-records).
Each pair of copies shares four triples and only `100` belongs to all
three. Build the indicator matrix with one row per triple and one
column per tagged pair. Its Smith factors check the quotient for this
example. Whether fewer records suffice is a separate question.

```pycon
>>> from sympy import Matrix, ZZ
>>> from sympy.matrices.normalforms import invariant_factors
>>> P = "100 110 200 210 001 011 101 121 211 221 002 012 112 122 202 222".split()
>>> def copy(f, g, h):
...     return {f[int(a)] + g[int(b)] + h[int(c)] for a, b, c in P}
>>> A, B, C = set(P), copy("103", "023", "310"), copy("213", "130", "203")
>>> len(A & B), len(A & C), len(B & C), sorted(A & B & C)
(4, 4, 4, ['100'])
>>> records = sorted(A | B | C)
>>> def pairs(t):
...     return {(i, t[:i] + t[i+1:]) for i in range(3)}
>>> labels = sorted(set().union(*(pairs(t) for t in records)))
>>> matrix = Matrix([[int(e in pairs(t)) for e in labels] for t in records])
>>> factors = [abs(x) for x in invariant_factors(matrix, domain=ZZ)]
>>> matrix.shape, factors == [1]*34 + [2]*3
((37, 48), True)

```

Here each observation is a complete **binary score table** on the
37 triples. The three independent parity checks give eight cosets,
each with $2^{34}$ tables. Taking $m=2$ gives $H_n=34n+3$. The
hidden choice survives across time even though any one table is
uniform over all $2^{37}$ possibilities.

#### What survives a restricted view?

Keep the same coordinate set $J$ at every tick. Projection $\pi_J$
sends a uniform coset to a uniform coset of $\pi_J B$ because all
fibers have equal size. The projected hidden class is itself uniform.
Repeating the calculation gives

```math
E_J=\log_2[\pi_J G:\pi_J B].
```

Start with the [two 21-record supports](record-torsion.md#equal-histograms-can-hide-different-canonical-ranks-on-21-records).
Both have one shared bit. To see it we must keep every coordinate in
the parity check, since any omitted bit there can complete either
parity. The smallest views have sizes 16 and 18. The first canonical
stages have ranks 5 and 3, precisely the numbers of coordinates we
can drop in these two cases.

**General result.** For every finite-index lattice in the standard
coordinate metric, a view’s excess entropy equals the full log index
minus the log covolume of the complementary section. The
[comparison and rigidity theorem](structural-recovery.md#5-when-predictive-information-measures-a-lattice-section)
shows exactly when the price-optimal views recover the canonical
chain. A threshold at a prescribed number of bits can fall between
its stages.

[Chapter CCXXVI](coordinate-excess-entropy.md) bounds the loss by the
defects of the successive quotient lattices. It also gives two lattices
with the same excess entropy in every labeled view and different full
polygons. [Chapter CCXXVII](forced-stages.md) uses these lattices to
separate recovery of a stage from recovery of the whole filtration.

The thesis varies window length along a sequence. Here the number
of ticks and the number of visible coordinates are separate variables.

## How the questions connect

Arrows show what to follow from one problem to the next. Dotted
arrows compare questions in different settings.

[Choosing a row](#from-a-sieve-reading-to-a-choice-of-experiment) · [Integer records](#from-knowing-an-answer-to-constructing-it-with-integers) · [Glue and geometry](#from-the-number-of-cosets-to-their-position) · [Rank and index](#where-rank-and-index-meet)

```mermaid
flowchart TD
    S["Sieve observations"] -->|new sites| R["Rank gain"]
    S -.->|combine readings| I["Integer records"]
    D["Digital filters"] -->|allowed inputs| I
    D -.->|test a swap| G["Glue and shifts"]
    I -->|missing cosets| X["Lattice index"]
    I -->|group equal slopes| T["Tensor grades"]
    X -->|which cosets?| G
    G -->|shift a fiber| H["Theta series"]
    G -->|move a layer| V["Voronoi cells"]
    X -->|denominator cost| F["Selected forms"]
    R -->|independence| F
```

### From a sieve reading to a choice of experiment

In the [ordered sieve](sieve-family.md#keep-the-prime-test), each row
retains a set of labels. Now reverse the question. Which cutoffs
could have produced a given reading? In the [two-row example](overlap-information.md#two-sieve-rows-recover-one-cutoff),
row 3 allows 38 or 42 and row 9 allows 42 or 58. The category
equation `A - (A - B)` keeps the shared label **42**.

At cutoffs [174097 and 174151](cutoff-recovery.md), each of those
rows gives the same answer at both cutoffs. This time [row 55 separates them](short-separators.md).
Why commit to a second row before seeing the [first answer](cutoff-recovery.md#a-second-row-that-always-works)?
Can a [fixed menu](observation-decisions.md#when-does-a-finite-menu-exist)
work for every pair? A [gcd test](primitive-slopes.md) gives all the
rows that fail on a given pair.

### From knowing an answer to constructing it with integers

Knowing all three pairs of a triple identifies it. Can every integer
score on the triples be written as a sum of three integer scores on
the pairs? In the [24-record example](record-torsion.md), a point
indicator fails, although three times that indicator works. The
missing functions are visible in the quotient by the lattice of
attainable scores. To [find the canonical stages of the record lattice](record-torsion.md#what-the-canonical-filtration-detects),
the calculation returns to [tensor grades](tensor-grades.md) to compare
slopes exactly and merge ties.

The [filter exchange](filter-equations.md) raises a similar question.
Both orders take input 3 to output 1. Their intermediate values are
3/2 and 2. A rewrite that must preserve integer states therefore needs
an extra test. The [shared middle lattice](path-lattices.md) gives
another example where agreement at the endpoints leaves an intermediate
constraint unresolved. The
[geometric comparison](arithmetic-rewrites.md#7-geometry-and-canonical-filtrations)
asks what survives when the metric is fixed as well.

### From the number of cosets to their position

Enlarge the square lattice by half a step along one axis. Reflection
in either axis preserves the enlargement. Swapping the axes moves the added
coset. [Finite glue](glue-extension.md) records where that coset sits.
[Shifted sections](shifted-sections.md) ask when two lattices admit
a common adapted basis.

Even when each lattice admits such a basis with the ambient lattice,
a [planar shift](planar-voronoi.md) can keep the section and projected
quotient metrics fixed and change a rectangle into a hexagon. The
[theta series example](theta-fibers.md) detects a shift by counting
points instead. Two points expected at squared norm 19/4 in the split
model appear at 5 in the actual lattice.

In the [stack of triangular layers](planar-attachment.md),
a shift can minimize mean error while leaving worst error unchanged.
The chapter returns to [glue and index](planar-attachment.md#8-integral-maps-and-category-equations)
to test which maps respect the attachment.

### Where rank and index meet

The [words](word-origins.md) `ababa` and `baaab` have the same counts
of ordered letter pairs, allowing gaps. Two observers each pick an
`a` independently and report whether it lies to the left or right
of the **same** hidden `b`. They always agree in `baaab` and can
disagree in `ababa`.

A similar loss of information occurs for [sieve supports](orbit-overlap.md).
Two supports can have identical pair counts yet cover
**55 or 66** sites across their translates. In the [finite census](overlap-information.md#one-extra-count-settles-the-rank),
one carefully chosen triple count separates those ranks. Each site
here labels an independent coordinate. For general vectors, count
the dimension gained [modulo the old span](overlap-information.md#what-does-one-map-add).

The [inclusion triangle](shared-obstructions.md#execute-the-inclusion-triangle)
then asks a second question. Start with the integer plane and adjoin
`(1/5, 0)`. Either `(1/5, 1)` or `(0, 1/5)` adds one direction to
the span of the chosen vectors. The first reuses a fractional class,
so the index stays at 5. The second raises it to 25.

The [selected-rank paper](../paper/selected-rank/README.md) needs
both quantities. Rank counts the independent forms. The index allowance
pays for denominators in the [Gram determinant](gram-floor.md#the-corrected-gram-determinant).
The sieve suggests keeping track of the same family in both bounds.
The arithmetic estimates still come from Theorems A, B and C.

## The README record

These entries keep the wording, order and links of the
[section before the move](https://github.com/kummahiih/python-lattice-filtration-equations/blob/afe9d7060e070e8e57019a461069f8407c52d6f1/README.md#research-directions).
The headings group them for reading. The digital filter work ran
alongside the geometry chapters, as the [dated snapshots](#history-by-date) show.

### Filtrations and geometry

[CCXIV](tensor-grades.md) groups equal slopes in tensor filtrations. [CCXV](full-sections.md) shows how the index of a sum in its saturation changes squared covolume. [CCXVI](glue-extension.md) characterizes which block isometries extend using the embedded glue subgroup. [CCXVII](local-degrees.md) compares signed local lengths and inherited projected volumes, including flags that cease to be canonical. [Section 9](shifted-sections.md) tests when two lattices admit a common adapted basis.

[CCXVIII — Planar Voronoi cells](planar-voronoi.md) compares a rectangle and a hexagon with identical inherited quotient metrics. Their worst and mean squared errors recover different lattice shapes.

[CCXIX — A plane followed by a line](planar-attachment.md) shows why the shift minimizing the mean error can preserve the worst error. The [next geometry question](continuation-prompt.md#extremal-attachments) asks when one shift minimizes both.

### Overlapping observations and sieve rows

[CCXX — How much dimension can overlap hide?](orbit-overlap.md) uses six sites from a quantum code to explain steps in two recent RH arguments. Two larger examples have the same period overlaps and category chain, yet their lattice ranks are 55 and 66.

**[What can overlapping observations tell us together?](overlap-information.md)** Use category equations to find the missing measurement, recover the rank in the sieve example and simplify two steps in the shortened Alpöge–Claude argument.

[CCXXI — How many sieve rows recover the cutoff?](cutoff-recovery.md) Any pair of the four rows works through 4095. Rows 3 and 9 fail later. A [second row chosen from the first answer](cutoff-recovery.md#a-second-row-that-always-works) always works from cutoff 9.

[CCXXII — How rare are ambiguous sieve readings?](short-separators.md) A short row separates an entire interval. Test [finite menus](observation-decisions.md) and see why [integer sums of pair readings](record-torsion.md) can miss a target that the pairs determine.

[CCXXIII — Which rows can still agree?](primitive-slopes.md) One gcd identifies every live row that fails on a pair. Use the resulting blocks to price a decision tree or [bound large candidate lists](large-fibers.md).

### Index and the selected rank

[CCXXIV — What does one more direction cost?](shared-obstructions.md) Compare two families of equal rank, then select short forms while certifying their joint arithmetic index.

[CCXXV — What can the selected forms pay for?](gram-floor.md) [Cancel the main height at the selected rank](../paper/selected-rank/README.md) and test when [two translates](frame-separation.md) can share a denominator.

### Research tools and digital filters

Use the [coverage map](lean-lattice-coverage.md) for local results, [research neighbors](../neighbors.md#ai-assisted-lattice-research-with-lean-proofs) for original sources and the [continuation prompt](continuation-prompt.md) for the next experiment.

**Parallel direction — [Sampled systems and digital filters](examples/sampled-systems.md).** [DSP I](sampled-filter.md) samples an RC circuit. [DSP II](filter-equations.md) asks when exchanging two filter equations preserves the output but changes the canonical filtration. [DSP III](stream-equations.md) reconstructs one equation from the integer records it accepts at every length. [DSP IV](arithmetic-rewrites.md) tests whether equivalent implementations admit an integral rewrite route. [DSP V](block-inverse.md) recovers multiple-input equations and shows when a state can travel by several routes together.

[Research guide](research-guide.md) · [Questions](../research/questions.md) · [Observations](../research/observations.md) · [Connections](../research/connections.md) · [Failed ideas](../research/failures.md)

## History by date

The first entry proposed an exact low-rank solver or a bounded search
for candidates, followed by a comparison of the original category
equation with simplified expressions.

**One change of direction is easy to miss.** On [24 December](https://github.com/kummahiih/python-lattice-filtration-equations/blob/2cc68342e1e66d68dfbc7b6b54d1869ffc516d83/README.md#research-directions)
the proposed CCXX asked when one layer shift minimizes both mean and
worst error. On [28 December](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e6680098f12b760cb7171b0734445a903eeba135/README.md#research-directions)
CCXX became the chapter on period overlaps. The geometry question
survives in [Extremal attachments](continuation-prompt.md#extremal-attachments).
The [research notebooks](../research/questions.md) keep individual
questions, observations, connections and failed ideas.

Each link below opens the **Research directions** section as it appeared
on that date. These are all 55 changes to the section along the
first-parent history of `main` through the [last README before this move](https://github.com/kummahiih/python-lattice-filtration-equations/blob/afe9d7060e070e8e57019a461069f8407c52d6f1/README.md#research-directions).
Read across each row from left to right. The link labels summarize changes.
The snapshots preserve the wording and the priorities at the time,
including questions that later moved into the [research guide](research-guide.md).

| December 2026 | Changes to the directions, in order |
| --- | --- |
| 2 Dec | [Low-rank solvers](https://github.com/kummahiih/python-lattice-filtration-equations/blob/87af7ac401a281961a40975e3fb388c29a0f7c61/README.md#research-directions) · [Guided candidates](https://github.com/kummahiih/python-lattice-filtration-equations/blob/255d4871bd5d186cd48134486746bfeb39a42250/README.md#research-directions) · [Equality saturation](https://github.com/kummahiih/python-lattice-filtration-equations/blob/f43db2f1be3f0d4862e4650d392d74e51b74ab1a/README.md#research-directions) · [Category algebra](https://github.com/kummahiih/python-lattice-filtration-equations/blob/b81cb0b36c44593532a346b26e0009a6bac45911/README.md#research-directions) · [Parametric families](https://github.com/kummahiih/python-lattice-filtration-equations/blob/955f39fd5b5c80fc285eace60955efa4a21f4129/README.md#research-directions) · [Unified examples](https://github.com/kummahiih/python-lattice-filtration-equations/blob/a0f8dac18a9d087ec0e558a4571facf8129c018f/README.md#research-directions) |
| 4 Dec | [Research neighbors](https://github.com/kummahiih/python-lattice-filtration-equations/blob/ea7fc24251c73d109dab46517d9fbe4619e5e6b0/README.md#research-directions) · [Source proofs](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e228d763c2bcea5dc648041bbd4002b1ca8388e3/README.md#research-directions) |
| 5 Dec | [Geometry plan](https://github.com/kummahiih/python-lattice-filtration-equations/blob/b380b6851c7d8089e313a0de9ccd9cd05f7a9c91/README.md#research-directions) |
| 6 Dec | [Pause in the plan](https://github.com/kummahiih/python-lattice-filtration-equations/blob/9e676bcfe87a787c56bcfb978544ec60544860e7/README.md#research-directions) · [Boundary conditions](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c33d74308a9c323a50cee43d0da9363e86acd10c/README.md#research-directions) · [Arithmetic plan](https://github.com/kummahiih/python-lattice-filtration-equations/blob/499262e3ab6efd517ab6ea2530eb824a2bfedac9/README.md#research-directions) · [Covering and quantization](https://github.com/kummahiih/python-lattice-filtration-equations/blob/56b272084f4edef5711378ecf56a093875f20e0b/README.md#research-directions) · [Retired experiments](https://github.com/kummahiih/python-lattice-filtration-equations/blob/a5e2e013191f2ec0ffdc56bec1a7e9e35498c3dd/README.md#research-directions) |
| 13 Dec | [Theta roadmap](https://github.com/kummahiih/python-lattice-filtration-equations/blob/7bb822ba1f4c41764e04f0642c8dbe8d76528cac/README.md#research-directions) |
| 14 Dec | [Theta fibers](https://github.com/kummahiih/python-lattice-filtration-equations/blob/ba75c4e7cd8d8417b0665187d43ab6c626487cc2/README.md#research-directions) · [Weighted kernels](https://github.com/kummahiih/python-lattice-filtration-equations/blob/1b62050f4fc4a583e907304d78723bd0daead18c/README.md#research-directions) · [Groupoid spans](https://github.com/kummahiih/python-lattice-filtration-equations/blob/ec0d5f839f3deec88b40ac45b759c6e62b4e6c54/README.md#research-directions) · [Fourier squares](https://github.com/kummahiih/python-lattice-filtration-equations/blob/d732c44dc0ae63c22c6a47130e0c6fe0a09f9378/README.md#research-directions) · [Chart agreement](https://github.com/kummahiih/python-lattice-filtration-equations/blob/5d951ca34108a4e8e668208ef7c2d26240b7a06d/README.md#research-directions) |
| 15 Dec | [Matrix Gauss sums](https://github.com/kummahiih/python-lattice-filtration-equations/blob/cb638c99a79b501a017403198b66100545cf14bd/README.md#research-directions) · [Lattice domains](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e5576a8a8c8d23f66cb37d567e0d971310ff77ed/README.md#research-directions) · [Nine-element examples](https://github.com/kummahiih/python-lattice-filtration-equations/blob/110b76c8b46ecf0ba575938ac1b5428663f6f034/README.md#research-directions) |
| 15 Dec | [Chain bounds](https://github.com/kummahiih/python-lattice-filtration-equations/blob/242c8eee024a15f577062b2fbbe56e96fe4a209a/README.md#research-directions) · [Shared middle lattice](https://github.com/kummahiih/python-lattice-filtration-equations/blob/de7315c797bf1ec37d82ef481fd9c42f57ed462f/README.md#research-directions) · [One prime](https://github.com/kummahiih/python-lattice-filtration-equations/blob/d01024d479bf0832f067ae9fdeb477a23e71d628/README.md#research-directions) · [Several primes](https://github.com/kummahiih/python-lattice-filtration-equations/blob/0c4428b4d027e5b0e9e09b6c0cffc4a5693141f1/README.md#research-directions) · [All primes](https://github.com/kummahiih/python-lattice-filtration-equations/blob/ade4492e23728adabec8f7ad932b5f5ee34dc7ae/README.md#research-directions) |
| 21 Dec | [Word observations](https://github.com/kummahiih/python-lattice-filtration-equations/blob/8d8192b0e121ba5b50673530f684ede5e1d90cd0/README.md#research-directions) · [Selection roots](https://github.com/kummahiih/python-lattice-filtration-equations/blob/739998c2ca9e6c8d5be0b50551fc18ad2bc2a77e/README.md#research-directions) · [Directed arrows](https://github.com/kummahiih/python-lattice-filtration-equations/blob/eef88ede28d5c70fe2198dfc303c13fee0c44ed5/README.md#research-directions) · [Filtration words](https://github.com/kummahiih/python-lattice-filtration-equations/blob/cd628b3cae03118c46b62704e4a87148eaa88083/README.md#research-directions) · [Missing denominators](https://github.com/kummahiih/python-lattice-filtration-equations/blob/c9e98f8aa6254c57444e19ddc300ebbc699039ae/README.md#research-directions) |
| 22 Dec | [Rounded counts](https://github.com/kummahiih/python-lattice-filtration-equations/blob/d87f7f300a8ef6a0c34b6bc0834c55a859b264ea/README.md#research-directions) |
| 24 Dec | [Tensor grades](https://github.com/kummahiih/python-lattice-filtration-equations/blob/f8e3d88ad1a0936c6ad13cedfeb97bb6a7ee290e/README.md#research-directions) · [Full sections and the proposed order](https://github.com/kummahiih/python-lattice-filtration-equations/blob/b8ab0d6854221730b5214570f8f7f81ec9a939ea/README.md#research-directions) · [Shorter README](https://github.com/kummahiih/python-lattice-filtration-equations/blob/3b9472da8cf57d038627a94fce68f371b4ff8923/README.md#research-directions) · [Finite glue](https://github.com/kummahiih/python-lattice-filtration-equations/blob/562946793c62434422015daeec6b0d63ca0d0660/README.md#research-directions) · [Local degrees](https://github.com/kummahiih/python-lattice-filtration-equations/blob/a8d27ca69791abbae884499e1924e5b6286f0afd/README.md#research-directions) |
| 24 Dec | [DSP I](https://github.com/kummahiih/python-lattice-filtration-equations/blob/b442fdde0d34ba5f039bfb5517dbf1becf7214b7/README.md#research-directions) · [Shifted sections](https://github.com/kummahiih/python-lattice-filtration-equations/blob/61b667c01161c2cbaefbaa5619d3c7e21c64d59a/README.md#research-directions) · [DSP II](https://github.com/kummahiih/python-lattice-filtration-equations/blob/545e87a18648b6bc2dfea320c6bdbbc6a33c0715/README.md#research-directions) · [Planar cells](https://github.com/kummahiih/python-lattice-filtration-equations/blob/37e3691dd9ba55e0ad4d1c568bcf1359ad409b23/README.md#research-directions) |
| 24 Dec | [DSP III](https://github.com/kummahiih/python-lattice-filtration-equations/blob/77b71e835c0d583491f7694215c7b8158d918127/README.md#research-directions) · [Layer attachments](https://github.com/kummahiih/python-lattice-filtration-equations/blob/2cc68342e1e66d68dfbc7b6b54d1869ffc516d83/README.md#research-directions) · [DSP IV](https://github.com/kummahiih/python-lattice-filtration-equations/blob/f1b0873a8c8a3ce3873e55e38546be46ad612219/README.md#research-directions) · [DSP V](https://github.com/kummahiih/python-lattice-filtration-equations/blob/cf184f22adee76cac8cbc95c45c5aa3d7935f1a2/README.md#research-directions) |
| 28 Dec | [Period overlaps](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e6680098f12b760cb7171b0734445a903eeba135/README.md#research-directions) · [Joint observations](https://github.com/kummahiih/python-lattice-filtration-equations/blob/f28ea2f108654fa77bfa6b5ab8d8ca1095352bdd/README.md#research-directions) · [Cutoff recovery](https://github.com/kummahiih/python-lattice-filtration-equations/blob/55aa713495fc80a6361de43f123bbda4e30ec615/README.md#research-directions) · [Short separators](https://github.com/kummahiih/python-lattice-filtration-equations/blob/16a34e98374d39177c2a054fe53250860a4202b8/README.md#research-directions) |
| 28 Dec | [Primitive slopes](https://github.com/kummahiih/python-lattice-filtration-equations/blob/6500e8a2a6bf208a07c45b2737e57812a1396735/README.md#research-directions) · [Shared obstructions](https://github.com/kummahiih/python-lattice-filtration-equations/blob/38bbea0c71691f1eaafcea88691078a188e2c9d2/README.md#research-directions) · [Selected rank](https://github.com/kummahiih/python-lattice-filtration-equations/blob/5752632c115ebc28d56f852f726788a3ed7acf9b/README.md#research-directions) |
| 29 Dec | [Paper and proof guide](https://github.com/kummahiih/python-lattice-filtration-equations/blob/446d8da62b1da19e95791797f989084d37c8a7a1/README.md#research-directions) |
