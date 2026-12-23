# CCVII — Correcting bursts in a circular record with category equations

**Intermediate research chapter · 23 December 2026**

A sensor fills a ring buffer. An interrupted write can damage the last
bits and the first bits together. The reader knows the slot order and
has a reliable checksum, but does not know where the damage starts.

**Design rule for equal pages.** With three pages of $B$ bits, save two
check pages separately. This corrects one burst spanning up to $B$ bits,
even across the end of the record. With five pages, four checks correct
two such bursts. More generally, $2q+1$ pages and $2q$ checks correct
$q$ bursts. The check pages are XORs of the first page with each later
page. This family uses the least possible reliable storage even if the
reader can use an arbitrary checker. [Theorem 4](#the-circular-classification) identifies all equality cases
and compares this classical construction with other burst codes.

[Runnable example](../paper/sieve-certificates/window_example.py) ·
[Implementation](../paper/sieve-certificates/checksum.py) ·
[Tests](../tests/test_switch_checksum.py) ·
[Earlier packing theorem](../paper/sieve-certificates/sieve-certificates.pdf) ·
[Independent proof and audit](https://github.com/kummahiih/exact-cutoff-classification/tree/189de8961f2b0a81677bb33a0216ce15c9cbdfbe)

## Run the three-page reader

Use bits numbered from zero, most significant bit first in each byte.
Start in the repository root with the package installed for the equation
example. The checksum and decoder themselves use the standard library.

```pycon
>>> from runpy import run_path
>>> api = run_path("paper/sieve-certificates/checksum.py")
>>> protect = api["protect_circular"]
>>> correct = api["correct_circular"]
>>> layout = correct(24, 8)
>>> original = bytes.fromhex("A6 3C 91")
>>> tag = layout.tag(original)
>>> layout.redundancy, tag.hex(" ")
(16, '9a 37')
>>> damaged = bytes.fromhex("56 3C 9E")
>>> layout.check(damaged, tag)
False
>>> fixed, flips, choices = layout.nearest(damaged, tag)
>>> fixed.hex(" "), flips, choices
('a6 3c 91', 8, 1)

```

The mask `F0 00 0F` changed positions 20–23 and 0–3. Each group
contains the same bit position from the three pages. After undoing
the two stored XORs, at least two of the three copies agree with the
original first-page bit. Vote and reapply the XORs.

**Why stop at eight?** At span nine, the following inputs have the same
trusted tag and can produce the same received word.

| Sent | Flipped positions | Received |
| --- | --- | --- |
| `A6 3C 91` | 0 and 8 | `26 BC 91` |
| `26 BC 11` | 16 | `26 BC 91` |

```pycon
>>> other = bytes.fromhex("26 BC 11")
>>> layout.tag(other) == tag
True
>>> ambiguous = bytes.fromhex("26 BC 91")
>>> layout.nearest(ambiguous, tag)[0] == other
True
>>> stronger = correct(24, 9)
>>> stronger.redundancy
20
>>> stronger.nearest(ambiguous, stronger.tag(original)) == (original, 2, 1)
True

```

The nearest word can be unique and wrong outside the promise. A
20-bit tag takes three bytes with four zero padding bits at the low end.
The cost theorem counts significant bits. It assumes the trusted tag,
layout, record length and starting position stay intact. These checks
cover accidental data errors and provide no authentication.

## What the equation sees

A tag is fixed **before** the reader sees the record. For each tag, one
ordinary category equation must accept exactly the raw subsets carrying
that tag. There are no auxiliary variables or precomputed input checks.
A decoder may then use the known fault bounds to repair a rejected word.

For each group store every nonleader XOR the leader. Store uncovered
positions literally. Set all leaders to zero and fill the remaining
positions from the trusted tag to obtain the reference $A$. Position
groups are disjoint. A record passes precisely when its difference from
$A$ is a union of entire groups.

For the three pages there are eight triples. On each triple draw a
directed cycle. Forbid a step from an unchanged position to a changed
one. This forces the three change indicators to agree. The tag enters
only in the constant $A$. Evaluate the [ordinary term of CCV](component-roots.md)
on the set of occupied positions.

```pycon
>>> from lattice_filtration_equations.semantics import context_equal
>>> frame, evaluate = layout.equation(tag)
>>> def root(data):
...     return context_equal(evaluate(layout.selection(data)), frame.C())
>>> root(original), root(other), root(damaged)
(True, True, False)

```

Here is the algebra behind that call. Addition and subtraction act by
union and difference on the two ports and arrow relation. Products keep
the outside ports and add arrows between the inside ports. A flat set
has equal ports and no arrows. Write $Z$ for the empty constant,
$F$ for the union of groups, $K$ for a singleton marker,
$Y=(X-A)+(A-X)$ and $D=F-Y$. Write $S(T)=Z\ast T\ast Z$ to close the ports.
Let $H$ be the sum of sealed singleton products for the cycle arrows.
The test for an empty result is

```math
T=D\ast(F-D),\qquad T-(T-H)+S((Y-F)\ast K)=Z.
```

The first summand retains forbidden steps, and the marker catches
changes at literal positions. A singleton group can use a loop. The
term can build a quadratic intermediate relation on a plain word.
For a large record, `check` compares the tag in linear time.

**Lattice interpretation.** In a tag class, changing one group gives
a difference vector with entries of magnitude one on the group and
zero elsewhere. Disjoint groups of size $s$ give an orthogonal basis
with Gram matrix $sI_g$. On a sieve program replace position $i$
by its whole switch support, then use the union for each group.
The diagonal now sums the original switch weights within each group.
The burst promise in that use counts ordered **switch indices**.
It does not describe physical bursts on the flattened incidence bits.

## Exact tag length for simultaneous faults

Let $c$ be the number of ordered bits, with $c\ge1$. Let $B$ be an
integer between zero and $c$. A window consists of $B$ consecutive
positions modulo $c$. An error may change **any subset** of the union
of $q$ such windows and up to $t$ further positions, in the same event.
Windows can overlap and have holes in their error patterns. Zero
budgets are allowed. A known erasure tells the reader exactly which
positions to ignore. An unknown error gives no such information.

**Theorem 1 (detection).** The following is the minimum trusted length
for detecting every nonempty allowed error with one equation per tag,
even for nonlinear encoders. It is also the minimum for recovering
known erasures with the same support budget.

If $qB+t\ge c$, use $r=c$. Otherwise the minimum is $r=c-g$ with

```math
M=c-qB,\quad L=t+1,\quad h=\left\lceil\frac{LB}{M}\right\rceil,\quad s=L+qh,\quad g=\left\lfloor\frac{c}{s}\right\rfloor.
```

Here $s$ is the smallest possible group that cannot be covered by
the allowed errors. Exactly $g$ such groups fit at once. For example,
on 23 positions, two five-position bursts plus one further flip give
$M=13$, $L=2$, $h=1$, $s=4$, $g=5$ and $r=18$.

```pycon
>>> uneven = protect(23, 5, bursts=2, extra=1)
>>> uneven.groups[0], len(uneven.groups), uneven.redundancy
((0, 5, 11, 17), 5, 18)

```

### Why arbitrary equations obey a group bound

Call a nonempty support **safe** if it is outside the error family.
Two distinct words of the same tag must differ on a safe support. The same
condition is necessary and sufficient for unique recovery after known
erasures, since two words indistinguishable on the survivors differ
only on the erased set.

For completeness, here is the [packing argument](../paper/sieve-certificates/README.md#what-the-category-equation-does).
A port of an ordinary term depends on one input bit, an arrow on at
most two. This follows by induction from the operations above. On
any two bits one of three rows agrees with their coordinatewise
majority on both. Thus the majority of three roots is a root.

In a nonempty tag class, link two varying columns when their XOR
is constant. This is an equivalence relation. For a varying column
$i$, choose a pair $x,y$ differing there with smallest difference
support size. For every other row $z$, the vote of $x,y,z$ agrees with
both endpoints where they agree, and copies $z$ where they differ.
It must equal the endpoint matching $z$ at $i$. Otherwise the vote
and the opposite endpoint give a smaller pair differing at $i$.
Therefore the difference support is precisely the linked class of
$i$. In particular, **each linked class is itself safe**.

If at most $g$ disjoint safe groups fit, one representative per linked
class determines each row. There are at most $2^g$ rows per tag.
Covering all $2^c$ inputs needs at least $c-g$ trusted bits.
Conversely, using $g$ disjoint safe groups as above costs exactly
$c-g$ bits. Every nonempty union of them is safe because the error
family is closed under subsets. This reduces the problem to packing.

### Lower bound by deleting one window

If $qB+t\ge c$, place windows end to end and use extra positions to
cover the rest. No two inputs can share a tag. Otherwise $M\ge L$
and $h\le B$. This also gives $s\le c$. When $B=0$ or $q=0$, a safe
group needs exactly $L$ positions at minimum.

**Deletion lemma.** Remove a window of $B$ consecutive positions
and close the gap, keeping cyclic order. If a group was safe for $q$
windows plus $t$ extra positions, its surviving part is safe for $q-1$
windows of the same length plus $t$ extra positions on the shorter ring.

Indeed, suppose the surviving part could be covered. Reinsert the
deleted window. Windows that avoid the new seam lift unchanged.
If $j$ windows cross the seam, their union together with the reinserted
window forms a consecutive arc of length at most $(j+1)B$. It can be
covered by at most $j+1$ original windows. If none cross, simply add
the removed window. The extra positions lift individually. This
covers the entire original group within its forbidden budget, a
contradiction. The argument allows overlapping windows.

Now fix $M,B,L$ and induct on $q$ at circumference $c=M+qB$.
For $q=0$ the lower bound is $L$. For $q\ge1$ take a safe group of
size $m$ and delete a densest window, containing $a$ members. Each
member lies in exactly $B$ of the $c$ possible windows. Averaging and
the induction hypothesis give

```math
mB\le ac,\qquad m-a\ge L+(q-1)h.
```

Suppose $a\lt h$. Then $m\ge L+qa$, so $(L+qa)B\le a(M+qB)$.
Cancellation gives $LB\le aM$, contradicting the definition of $h$.
Thus $a\ge h$, which proves $m\ge L+qh=s$. For example, at $c=24$, $q=2$, $B=9$, $t=0$, a bound from the
average fraction outside two adjacent windows would give only four
positions. Deletion forces five.

### Matching construction

Put $g=\lfloor c/s\rfloor$. For $0\le i\lt g$ construct group $i$
using one position in each of $s$ layers.

```math
p(i,k)=i+\left\lfloor\frac{kc}{s}\right\rfloor,\qquad
0\le k\lt s.
```

Successive layer starts, including the final endpoint $c$, are at
least $g$ apart. The groups are therefore disjoint. On the unrolled
ring the number of group $i$ positions strictly before $x\ge0$,
starting with $k=0$, is

```math
P_i(x)=\left\lceil\frac{(x-i)s}{c}\right\rceil,\qquad
P_i(x+c)=P_i(x)+s.
```

This follows by solving $p(i,k)\lt x$ for $k$. We have $is\lt c$,
so there is no negative count at zero. Consequently every circular
window contains at most $\lceil Bs/c\rceil$ members of the group.
This is at most $h$ since $sB\le hc$ is equivalent to $LB\le hM$.
Even $q$ windows plus $t$ arbitrary positions cover at most
$qh+t=s-1$ members. All $g$ groups are safe. The lower bound on
group size rules out a further group. This proves Theorem 1.

## Unknown errors and known erasures together

**Theorem 2 (correction).** Allow unknown errors in $q$ windows plus
$t$ extra positions, and known erasures in $e$ windows plus $u$ extra
positions. All window spans are at most $B$. The minimum tag length
is the detection cost of Theorem 1 with the replacement

```math
(q,t)\longmapsto (Q,T)=(2q+e,\ 2t+u).
```

**Why double only the unknown faults?** If two possible senders yield
the same readout, their difference lies inside the known erased set
and the union of their two error supports. Conversely, split any
difference covered by $Q$ windows and $T$ extras into one erasure
budget and two error budgets. Assign overlaps to just one budget.
Erase the first part. On each remaining differing position change
the designated sender's bit to that of the other sender. This produces
a common observation. Thus the doubled detection condition is necessary
and sufficient for any decoder.

**A linear decoder.** Construct the groups of Theorem 1 using $Q,T$.
After XOR with the trusted reference, every original group was constant.
At most $eh+u$ positions in it are erased. Of the survivors at most
$qh+t$ are wrong. The construction gives

```math
s-(eh+u)=2(qh+t)+1.
```

A strict majority of surviving positions is always correct. Restore
literal positions from the tag and undo the XOR. When $QB+T\ge c$,
the tag is a complete copy. With indexed bits and word-sized integer
arithmetic, layout construction, checking and decoding each take
linear time and space. This cost includes reading the record. It
assumes at most one erasure index per position in the input list.

| Record | Promise in one read | Trusted bits | Group size |
| --- | --- | --- | --- |
| 24 bits | Correct one 8-bit burst | 16 | 3 |
| 24 bits | Correct one 9-bit burst | 20 | 5 |
| 32 bits | Correct one 8-bit burst and a known 8-bit erasure | 24 | 4 |
| 40 bits | Correct one 8-bit burst and one extra flip | 32 | 5 |
| 40 bits | Correct two 8-bit bursts | 32 | 5 |

```pycon
>>> mixed = correct(32, 8, erased_bursts=1)
>>> sent = bytes.fromhex("A6 3C 91 7E")
>>> received = bytes.fromhex("00 C3 91 7E")
>>> mixed.nearest(received, mixed.tag(sent), erased=range(8)) == (sent, 8, 1)
True
>>> plus = correct(40, 8, extra=1)
>>> msg = bytes.fromhex("A6 3C 91 7E 52")
>>> plus.nearest(bytes.fromhex("56 3D 91 7E 5D"), plus.tag(msg)) == (msg, 9, 1)
True

```

**When the equation costs nothing extra.** Let $c=(2q+e+1)B$ with
$B\ge1$ and no scattered flips or erasures. Then $h=1$, $g=B$
and $r=(2q+e)B$. Fix one clean page and allow all fillings of the
others. Two equal tags among these fillings would give an ambiguous
readout by the splitting argument. Even an unrestricted checker needs
that many bits. The groups are precisely the vertical columns of the
pages. This proves the rule at the start of the chapter. For three
4 KiB pages it corrects one burst spanning up to 32,768 bits using
8 KiB kept separately.

For isolated flips the economic conclusion changes. For example,
unrestricted parity detects one flip with one bit, whereas a single
equation per tag requires $\lceil c/2\rceil$ trusted bits.

## One layout for a fixed storage budget

A designer may have $R$ reliable bits before knowing whether the
dominant fault will be a few long bursts or many scattered changes.
Can the layout give every detection guarantee affordable with $R$?

**Theorem 3 (common span).** Fix $c$, a single maximum window span
$B$ and $0\le R\le c$. One layout of $R$ bits detects every error
family $(q,t)$ whose individual minimum in Theorem 1 is at most $R$.
The same layout recovers known erasures for any one of these families.
The family used in an event need not be announced. In particular,
the optimum for a list of alternative requirements at a common span
is the largest of the separate optimum tag lengths.

This statement concerns alternative budgets for one event. Adding the
faults from two budgets creates a different requirement. The span must
stay fixed. Use `correct_circular` for the majority decoder of Theorem 2.
When even the fault type is unknown, [CCVIII](alternative-faults.md)
shows why correction needs mixed pairs of budgets.

### How many group members can the windows cover?

A full copy handles $R=c$. For $B=0$ use $c-R$ disjoint groups of size
$\lfloor c/(c-R)\rfloor$ and store unused bits literally.
Otherwise put $g=c-R$, $s=\lfloor c/g\rfloor$ and define

```math
\ell=\left\lfloor\frac{sB}{c}\right\rfloor,\qquad
m=\left\lfloor\frac{\ell c}{B}\right\rfloor,\qquad
v=s-m,\qquad A_q=q\ell+\min(q,v).
```

For $qB\lt c$ the largest number of further flips that can be
guaranteed is $s-A_q-1$. A negative value means that even the windows
alone exceed the budget.

To see this, a tag length at most $R$ is possible exactly when the
minimum safe group size in Theorem 1 is at most $s$. For $L=t+1$
that condition amounts to finding an integer $h\ge0$ such that

```math
L \le \min\left(s,\left\lfloor\frac{hc}{B}\right\rfloor\right)-qh.
```

Indeed the right side encodes both $L+qh\le s$ and
$LB\le h(c-qB)$. Up to $h=\ell$ the right side is nondecreasing
because $c/B\gt q$. From $\ell+1$ onward it is nonincreasing.
The better of these two values is
$\max(m-q\ell,s-q(\ell+1))=s-A_q$.
If $qB\ge c$ only the full copy suffices.

### Packing groups that attain all these bounds at once

It suffices to construct $g$ disjoint groups of size $s$ so that every
$q$ windows cover at most $A_q$ members of **each** group.

If $v=0$, the layers in Theorem 1 meet every window in at most $\ell$
positions per group. If $v\ge\lfloor c/B\rfloor$, the same layers give
at most $\ell+1$ per window and every relevant $q$ is at most $v$.
Both cases give the required bound.

Otherwise make each group from $m$ core positions and $v$ additional
positions. Require at most $\ell$ core positions and at most one
additional position per window in each group. This implies the bound
$q\ell+\min(q,v)$. Here is how to fit all the groups without overlaps.

Write $D(a,b)$ for the slots $j$ in $0$ through $c-1$ where
$\lfloor(j+1)a/b\rfloor$ exceeds $\lfloor ja/b\rfloor$, for
$0\le a\le b$. There are $\lfloor ca/b\rfloor$ slots by telescoping.

1. **If $B\ge g(\ell+1)$**, take core slots $D(g\ell,B)$. There are
   at least $gm$. Each full period of length $B$ has $g\ell$ slots.
   A window crossing the seam also has at most $g\ell$. For a suffix
   of length $d$ the count is at most $\lceil dg\ell/B\rceil$.
   The prefix of length $B-d$ has exactly
   $g\ell-\lceil dg\ell/B\rceil$. Choose $g$ unused residues from
   the first period and repeat them over the first $v$ periods for
   the additional slots. The gap around the seam is at least one
   period for each residue, so a window meets at most $g$ of these slots.
2. **If $B\lt g(\ell+1)$**, let
   $n=\max(gm,c-\lfloor cg/B\rfloor)$. Take $D(n,c)$ as core slots
   and its complement as the additional slots. We have
   $n\le\min(\lfloor cg\ell/B\rfloor,c-gv)$.
   In fact $gm\le c-gv$ since $gs\le c$, and
   $gv\le\lfloor cg/B\rfloor$. Also $gm\le\lfloor cg\ell/B\rfloor$.
   Finally $g(\ell+1)\ge B+1$ and $c\ge B$ imply that
   $\lfloor cg\ell/B\rfloor+\lfloor cg/B\rfloor\ge c$.
   Thus both lists have enough positions. Periodic floor differences
   give at most $\lceil Bn/c\rceil\le g\ell$ core slots and at most
   $\lceil B(c-n)/c\rceil\le g$ other slots in any window.

Keep the first $gm$ core slots and the first $gv$ additional slots,
each in increasing order. Distribute each list separately in round-robin
order to the $g$ groups. Window hits in each list are consecutive in
cyclic order. Each retained list has length divisible by $g$, so its
order of group labels continues across the seam. The two per-group
bounds follow, proving Theorem 3. This construction needs linear work
and space in $c$.

### Why the layout and the span matter

On nine positions with seven trusted bits and span three, one layout
detects two bursts or any three scattered flips.

```pycon
>>> shared = api["budget_circular"](9, 3, 7)
>>> shared.groups
((1, 4, 7, 0), (2, 5, 8, 3))
>>> shared.redundancy
7

```

Each group contains three equally spaced positions. Two windows cannot
cover these three. A fourth member per group protects against three
arbitrary flips. By contrast the equally spaced layer construction
at size four would put $0,2,4,6$ together, covered by windows starting
at 0 and 4. A Hamming vote on the shared layout can tie if positions
0 and 1 change. The detection theorem alone gives no majority decoder.

**A counterexample with different spans.** Keep the two span-three
bursts but replace the other requirement by one span-two burst plus
two scattered flips. The individual minimum group sizes are three
and four. A four-position group safe for the second must have no
adjacent pair. Its cyclic gaps must therefore be $2,2,2,3$ up to
rotation. Two span-three windows cover the two disjoint pairs at gap
two. A five-position superset of $0,3,6$ is safe for both requirements.
The joint minimum is thus five, so only one group fits and eight tag
bits are necessary. The separate costs were six and seven.

## Equality at the puncturing bound

When can the reader spend exactly one trusted bit per position that
might disappear? First consider **any** family of supports closed under
taking subsets. Puncturing means deleting positions. The remaining
coordinates are the survivors. Take the complements of maximal allowed
supports as the edges of a hypergraph on the record. Let $D$ be its
smallest edge size. Projection onto any edge must distinguish all
same-tag rows. Thus a tag class has at most $2^D$ rows, and even an
unrestricted reader needs at least $c-D$ trusted bits.

**Survivor coloring.** A safe group meets every edge. Thus the maximum
number $g$ of disjoint safe groups is the **polychromatic number** of
the hypergraph, the most colors such that every edge contains every
color. Color each group separately and distribute unused positions
arbitrarily. Conversely the color classes themselves are safe groups.
An empty edge gives $g=0$. See [Bollobás, Pritchard, Rothvoß and
Scott](https://people.maths.ox.ac.uk/scott/Papers/coveringsjournal.pdf#page=2).
By the linked-column argument the exact one-equation cost is $c-g$.

For $D\gt0$ the lower bound is attained exactly when $D$ colors work.
Every shortest edge then contains each color once. There is also a
restriction on **every** optimal encoder, including nonlinear ones.
At length $c-g$ every tag class must contain $2^g$ rows, since the
classes partition the entire cube and each has at most that size.
It must therefore have $g$ linked classes and realize every choice of
their representatives. Each tag class is a translate under XOR of a
cube of independent switches, with other coordinates fixed. In general
the groups can depend on the tag.

### Several translated survivor masks

Let the positions form a finite abelian group $G$. Suppose we require
recovery from every translate of each survivor set $S$ in a nonempty
family, with minimum size $D\gt0$. Larger surviving sets are allowed.
For one set, [Axenovich et al., Theorem 6](https://math.colgate.edu/~integers/t18/t18.pdf#page=10)
identify the full number of colors with tiling by translations. The
following version lets different masks share a reader.

**Common complement criterion.** The puncturing bound is attained
if and only if there is one set $T$ such that

```math
D\lvert T\rvert=\lvert G\rvert,\qquad S+T=G\quad\text{for every required }S.
```

Indeed let $C$ be one of $D$ color classes. It meets every translate
of a minimum mask exactly once. Counting incidences over all translates
with multiplicity gives $D\lvert C\rvert=\lvert G\rvert$. Meeting every
translate of $S$ means $C-S=G$, so $T=-C$ works. Conversely choose a
minimum mask $S_0$. Each element of $G$ has a unique decomposition in
$S_0+T$ by the cardinality condition. Thus the $D$ sets $-s-T$ for
$s\in S_0$ partition $G$. Each meets every translate of every required
mask since $S+T=G$. They supply the switches and hence the equation.
For example on six positions the survivor masks $\lbrace0,1\rbrace$
and $\lbrace0,2\rbrace$ fail together. The first forces alternating
colors and the second sees only one. Replacing the second by
$\lbrace0,3\rbrace$ makes both work.

### The circular classification

**Theorem 4 (rigidity).** Use detection parameters $Q,T$ as in
Theorem 1, or substitute the doubled parameters of Theorem 2 for
correction. Put $D=c-QB-T\gt0$. A tag of exactly $QB+T$ bits works
with one ordinary equation per tag if and only if

```math
(Q=0\ \text{or}\ D\mid B)\qquad\text{and}\qquad
(T=0\ \text{or}\ D=1).
```

Whenever it works, the tag partition is unique up to renaming tags.
Each tag fixes all page XORs relative to the first page of length $D$.
Equivalently the differences in every tag class are repetitions of a
free $D$-bit word. The difference lattice has Gram matrix $(c/D)I_D$.
If $QB+T\ge c$, the only possibility is to distinguish every word.

**Proof.** Any consecutive $D$ positions can be the survivors. Put the
$Q$ windows side by side and use $T$ further positions in the complement.
In a class of size $2^D$ every such window therefore meets all $D$
linked groups exactly once, with no fixed positions. Shift the window
one place. The incoming position must belong to the outgoing group.
Hence the group labels have period $D$. Going around the ring forces
$D\mid c$, since a nonzero remainder would repeat a label within a
$D$-window. The groups are exactly the residue classes modulo $D$.
Every combination occurs, so all tags use cosets of the same code.

There are $n=c/D$ marks per group. A $B$-window covers at most
$\lceil B/D\rceil$ of them. Starting at the next uncovered mark
repeatedly attains the bound until the group is exhausted. For $B=0$
there are no hits. A group is safe precisely when

```math
Q\lceil B/D\rceil+T\lt n=1+(QB+T)/D.
```

The left side is an integer at least $n-1$. Equality with $n-1$
requires both rounding losses to vanish, giving the displayed
conditions. Conversely these conditions imply $D\mid c$ and the
periodic groups are safe. The relative XOR checks give the required
equation. This proves Theorem 4.

### What changes with an unrestricted checker?

The repeated-page code is the interleaved repetition construction of
[García Villalba, Sandoval Orozco and Blaum, Lemma 2.1](https://doi.org/10.1016/j.cam.2014.12.022).
After subtracting the trusted reference the constructions coincide.
The same paper supplies tests of the limits of Theorem 4.

- At six bits the two generator rows `111010` and `010101` after
  Lemma 2.1 give another optimal code correcting a single span-two
  burst. Their vote with zero is `010000`, outside the code. Four
  trusted bits are attainable with either checker, but that particular
  class cannot be the roots of an ordinary equation.
- At seven bits use the rows `1001110`, `0100111`, `0011101` after
  their Theorem 2.1. Every nonzero sum of rows needs at least three
  span-two windows. Its eight-word code and its translates therefore
  correct one burst using a four-bit coset index. Four is optimal by
  puncturing. The vote of the first two rows with zero is `0000110`,
  outside the code. Here $D=3$ does not divide two. Theorem 1 gives
  $s=3$ and just two groups, so **every** one-equation scheme needs
  five bits.
- Even on three eight-bit pages, the task matters. Detecting one
  eight-bit burst or restoring known erasures within one window takes
  eight unrestricted bits by XOR of all pages. No window hits the
  same column twice. Theorem 1 costs twelve. Correcting an unknown
  burst costs sixteen bits for both readers.

The [independent audit](https://github.com/kummahiih/exact-cutoff-classification/tree/73dbc9597c048440e70ff5265b3ea96cb16b3a49) enumerates the two short codes.
Its Lean proofs `signed_shift`, `slide` and `periodic_safe` cover a
majority-preserving coordinate on a full cube, the one-step change of
colors and the last arithmetic equivalence. The counting, tiling and
classification arguments above are mathematical proofs. See the
[literature comparison](../neighbors.md#when-the-puncturing-bound-is-sharp)
and [CCVIII](alternative-faults.md) for a different restriction on the
reader, requiring a unique nearest word.

## Evidence and limits

The [independent verifier](https://github.com/kummahiih/exact-cutoff-classification/tree/189de8961f2b0a81677bb33a0216ce15c9cbdfbe)
runs without the producer. `Window.lean` proves the averaging step
`dense`, the arithmetic of the induction `peel`, the ordered
positions and the per-window upper bound `construction`.
`Checksum.lean` proves the linked-column difference assertion.
The lifting argument across the seam, counting tag classes, correction
with erasures and Theorem 3 are written proofs. There is no claim of
an end-to-end formalization.

- The verifier compared subset packing and error sets for 3,850 profiles
  each for detection and correction through ten bits. It also checked
  432 mixed profiles with known erasures through six bits.
- The collection tests enumerate all 3,072 distinct nonzero error
  patterns of circular span at most eight on 24 positions. They compare
  the category evaluator with the tag test on all 128 seven-bit records
  for one tag. For Theorem 3 they check 1,570 choices of length, span,
  window count and budget through eleven positions against exhaustive
  support and window searches.
- These tests are finite. The proofs use no cutoff or test range.
  [Research neighbors](../neighbors.md#circular-bursts-and-balanced-positions)
  covers prior work on cyclic burst distance, tuple domination and
  balanced words. Priority for these exact bounds is open.

From the repository root with the package installed, run

```bash
python paper/sieve-certificates/window_example.py
python -m doctest doc/circular-checksums.md
python tests/test_switch_checksum.py
```
