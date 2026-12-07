# XIX. Partially observed category equations

In XVIII all missing rows were completely unknown. This increment
changes the observation model, not the original category algebra.
A finite labeled frame and an explicit set K of observed pairs
accompany the actual upstream category term. A frozen edge in K
is a known one; a pair in K without an edge is a known zero.
A pair outside K is unobserved. It is not asserted absent.
Every frozen edge of a frame row must be in K. Unrelated edges
and both exposed interfaces are preserved.

## 1. One observed bit breaks a geometric ambiguity

Observe A={x,y} and independently specify the target Gram

$$
G=\begin{pmatrix}3&1&1\cr 1&2&0\cr 1&0&2\end{pmatrix}
$$

in row order a,d,e with regularizer one. Its unregularized kernel
has primitive relation a-d-e=0. Both (D={x}, E={y}) and its
label-swapped alternative realize the entire Gram. The kernel alone
has four solutions, because each column can independently choose
which of D,E receives the incidence.

    >>> from lattice_filtration_equations.masked_examples import *
    >>> p,k,f = check(split())
    >>> p.status, k.count, f.count
    ('stalled', 4, 2)
    >>> p.result is None
    True

Now independently observe d(x)=1, adding an actual frozen edge to
the partial category term. The kernel forces e(x)=0. But even now
the kernel leaves two choices at y. This is a distinction between
full-Gram uniqueness and kernel uniqueness, not a contradiction.

    >>> p,k,f = check(split(1))
    >>> p.status, k.count, f.count
    ('verified', 2, 1)
    >>> [(s.kind,s.forced) for s in p.steps]
    [('kernel', (('e', 'x', 0),)), ('diagonal', (('d', 'y', 0),)), ('kernel', (('e', 'y', 1),))]

The diagonal of G requires exactly one incidence in D. Since x
is already observed present, y must be absent. Now the known
neighborhoods on the remaining unknown region of E allow the
actual category expression X-Y: re-root A and D at e, restricted
to that region. The inferred positive star adds precisely e(y).
The earlier negative deductions change the observation mask, not
the category term. Each step retains its own before-state mask
through replay, and the final frozen edges, connector and exposed
interfaces are checked independently.

    >>> p.steps[-1].labels
    ('masked-difference',)
    >>> p.metric_certificate().pullback() == ((3,),)
    True
    >>> p.result.sources == p.observation.term.sources and p.result.sinks == p.observation.term.sinks
    True
    >>> p.verify()
    True

The typed relation metric is r times the squared coefficient length,
verified on the independently reconstructed full Gram. The relation
does not assert a graph rewrite or a canonical filtration.

## 2. Known absence matters

Observe d(x)=0 instead. No extra frozen edge is added. The original
graph has exactly the same edges as the unmasked case, but the
observation mask differs. Now e(x)=1, and the exact row cardinality
forces d(y)=1. The unique full-Gram solution is the opposite one.

    >>> p,k,f = check(split(0))
    >>> p.known_after['d','x'], p.known_after['d','y']
    (0, 1)
    >>> p.known_after['e','x'], p.known_after['e','y']
    (1, 0)
    >>> p.verify()
    True

A third, observed-zero column forces both unknown rows absent there,
even while the first two columns remain ambiguous. The local solver
can record these forced individual bits before any complete row is
known. With diagonal propagation disabled, even a positive
observation stalls after the first negative deduction.

    >>> p,k,f = check(split(zero_column=True))
    >>> p.status, p.known_after['d','z'], p.known_after['e','z']
    ('stalled', 0, 0)
    >>> ex = split(1)
    >>> local = solve_masked(ex.observation,ex.gram,diagonal=False)
    >>> local.status, local.known_after['e','x'], ('e','y') in local.known_after
    ('stalled', 0, False)

## 3. Exact restricted decoding and row counts

For each certified kernel relation c and column v, let U be its
unobserved support at v. Enumerate only the binary choices on U
satisfying

$$
\sum_{i\in U}c_i x_i=-\sum_{i\notin U}c_i A_{iv}.
$$

Terms with zero coefficient are ignored. If no choice exists,
the forced prefix is contradictory. Any bit shared by all
choices is forced even when the whole choice is not unique.
Columns exceeding the per-premise pattern cap are skipped.
For row i let n be its currently observed ones, m its unobserved
positions and t=Gii-r its required cardinality. Feasibility requires
0<=t-n<=m. If t=n every missing bit is zero; if t=n+m every
missing bit is one. Other cases remain unresolved. These diagonal
premises couple columns, unlike the kernel constraints.

The scheduler scans certified relations, then diagonal premises,
restarting after each progress step. Raw mode uses the exact primitive
rational kernel basis; pool mode retains all certified alternatives.
Integer provenance and the span are verified by the existing discovery
certificate. Every step is replayed with its exact observation prefix.
A full result is exposed only when every incidence is known and the
entire target Gram agrees entrywise. Rank-zero kernels have no
positive-rank relation inclusion; the metric certificate returns None.

The restricted difference formula uses the region where A and B
are known and the target D is unobserved. When more general premises
force positive bits, use ternary signature cells: for every support
row let K be the re-rooted observed-domain star, P its observed
positive star, and U the explicit universe star. Unknown, positive
and negative classes are U-K, P and K-P. Intersect matching classes
by subtraction from U, then union the cells. This construction uses
only the prior known domains, observed positives and the declared
frame; it does not insert a hidden inferred destination as a leaf.
A cardinality saturation to ones uses U-K. For every candidate the
actual frozen edges are checked, then addition and boundary repair
restore the original exposed interfaces.

## 4. A genuinely ambiguous column can force individual bits

For the weighted relation a+b=d+e+2f, the input a=1,b=0 admits
two choices: d=1,e=0,f=0 or d=0,e=1,f=0. Thus the carry f
is forced absent even though the entire local assignment is
not unique. A full seven-column target is specified by the
seven admissible signatures, with two interchangeable columns
x,y having the input a=1,b=0. All other output columns and all
input incidences are observed. The exact kernel contains the
weighted relation; it forces both carry bits to zero while
the two remaining columns are still individually ambiguous.

    >>> p,k,f = check(weighted_consensus())
    >>> p.status, k.count, f.count
    ('stalled', 4, 2)
    >>> [p.known_after['f',v] for v in 'xy']
    [0, 0]
    >>> ('d','x') in p.known_after
    False

Observe d(x)=1 as well. The combined kernel and cardinality
premises now force the other bits, and the general ternary
signature formula constructs the positive e(y) without reading
a hidden output edge.

    >>> p,k,f = check(weighted_consensus(1))
    >>> p.status, k.count, f.count
    ('verified', 2, 1)
    >>> any('masked-signature' in s.labels for s in p.steps)
    True

## 5. Controls and scope

The executable batch includes masked and unmasked split, negative
observation, kernel-only, zero-column consensus, contradictory
observations, wrong full Gram, diagonal-only and width-limited cases.
The independent simultaneous kernel control counts all solutions
by multiplying per-column counts, ignoring diagonal constraints.
The separate exhaustive full-Gram oracle tests small global binary
assignments directly against the entire Gram without kernel or
formula synthesis. It distinguishes actual full-Gram ambiguity
from underdetermination by the available premises. Both oracles have
explicit caps; a capped result is inconclusive.

    >>> [(e.name,check(e)[0].status) for e in batch()]
    [('unmasked', 'stalled'), ('positive', 'verified'), ('negative', 'verified'), ('kernel-only', 'stalled'), ('unmasked', 'stalled'), ('contradiction', 'infeasible'), ('wrong-overlap', 'inconsistent_gram'), ('cardinality-only', 'verified'), ('width-limited', 'stalled'), ('weighted-consensus', 'stalled'), ('weighted-observed', 'verified')]

    >>> ex = next(e for e in batch() if e.name=='width-limited')
    >>> p,k,f = check(ex)
    >>> p.status, f.count, p.result is None
    ('stalled', 2, True)

The regression exhausts all 81 ternary observation assignments
to the four D,E incidences of the two-column split. It compares
every outcome with the independent full-Gram oracle.
Run python -m lattice_filtration_equations.masked_examples for
actual expressions, integer provenance, raw append, repaired term,
mask updates and exact counts. Arithmetic pattern tests, diagonal
checks, formula-cell counts, independent global assignments and
actual expression costs are reported separately. Formula-cell counts
are not operation counts or runtime measurements.

Lean proves observed split implications, two-bit cardinality
saturation, the two-column reconstruction and restricted difference
edge identity. General cardinality propagation, the scheduler and
Python correspondence are not formalized. No arbitrary full-Gram
solver, partial-mask completeness theorem or performance gain is
claimed. Pair-overlap constraints are still checked only at full
completion; they may offer further genuinely geometric deductions.

## 6. Verified experimental measurements

[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46910920415)
passed on Python 3.10/3.12 (151 unit tests, 780 doctests, executable
collections and dependency audits) and all six Lean modules. PR #34
merged only after that success. Two earlier heads had documentation
failures (printed Fraction representation, then a positional example
lookup after extending the batch); the corrected head passed.
The parallel push workflow encountered a Lean bootstrap HTTP 403;
the PR workflow succeeded on the identical source head.

| Example | Local result | Kernel solutions | Full-Gram solutions | Local pattern tests | Diagonal checks | Formula cells | Final tree cost |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Unmasked split | Stalled | 4 | 2 | 8 | 3 | 0 | — |
| Positive observation | Verified | 2 | 1 | 16 | 5 | 1 | 32 |
| Negative observation | Verified | 2 | 1 | 16 | 5 | 2 | 41 |
| Kernel-only positive | Stalled | 2 | 1 | 11 | 0 | 0 | — |
| Extra zero column | Stalled | 4 | 2 | 21 | 3 | 0 | — |
| Contradiction | Infeasible | 0 | 0 | 1 | 0 | 0 | — |
| Wrong overlap | Inconsistent Gram | 1 | 0 | 0 | 2 | 0 | — |
| Cardinality-only | Verified | 4 | 1 | 0 | 5 | 0 | 19 |
| Width-limited | Stalled | 9 | 2 | 0 | 0 | 0 | — |
| Weighted consensus | Stalled | 4 | 2 | 34 | 5 | 0 | — |
| Weighted observed | Verified | 2 | 1 | 42 | 8 | 1 | 184 |

The simultaneous kernel control used respectively 8, 6, 6, 6,
12, 5, 2, 4, 16, 21 and 17 pattern tests. The independent small
full-Gram oracle examined respectively 16, 8, 8, 8, 64, 4, 1, 4,
64, 64 and 32 global assignments. These are different search
spaces, not elapsed-time comparisons. The local width-limited
case deliberately used cap one; its oracle did not use this cap.
All positive results agree with the unique full-Gram oracle
realization; all rejected full assignments have oracle count zero.

The split example shows why observation masks and exact diagonal
premises are genuinely different from columnwise kernel constraints.
The weighted example goes further: the carry bit is forced in
columns that still admit two different binary assignments. The
remaining ambiguity is not hidden by synthesizing a graph. The next
step is to investigate off-diagonal overlap bounds as active proof
premises, including relational product-zero constraints that do not
force either individual bit. The current scheduler uses no such
off-diagonal inference and cannot claim completeness for full-Gram
reconstruction or a computational speedup.

**Python example source:** [`masked_examples.py`](../src/lattice_filtration_equations/masked_examples.py)
