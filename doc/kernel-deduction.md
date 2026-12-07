# XVI. Discovering compositional premises from geometry

XV supplied a human-selected system of incidence relations. This
increment supplies only a partial category term, labeled frame,
unknown rows and independently specified target Gram. The program
must discover the relation system before performing category deduction.
No missing adjacency rows or human-selected rules enter the search.

## 1. Exact kernel and sparse relation selection

For a target $G=AA^T+rI$, write $H=G-rI$. The target must be symmetric
integral, r positive integral, and H positive semidefinite. If a
binary realization exists, its kernel obeys

$$
Hc=0\ \Longrightarrow\ c^THc=\lVert A^Tc\rVert^2=0
\ \Longrightarrow\ A^Tc=0.
$$

Compute a rational nullspace basis by exact arithmetic, clear
denominators and primitive-normalize each vector. This gives a
rational basis B, not necessarily a basis of the integral kernel
lattice. Search bounded integer combinations of these vectors.
Normalize the resulting line by its signed gcd. Record integer
weights w and nonzero divisor d with

$$
dc=\sum_i w_i B_i.
$$

Every candidate independently checks this identity, $Hc=0$ and the
exact regularized norm $c^TGc=r\lVert c\rVert^2$. The signed divisor
does not change the zero constraint. The enumeration skips redundant
sign reversals and searches by increasing number of nonzero basis
weights, bounded coefficient radius and total combinations examined.
The raw basis is always retained, even at zero combination budget.
Greedily select independent vectors in order of support size, squared
length and lexicographic coefficient order, until the rank equals
the kernel dimension.

This is a sparse **rational spanning basis**: if a graph satisfies its
zero constraints, it satisfies the whole kernel. It is not necessarily
an integral lattice basis, a reduced basis, or a canonical filtration.
The selection is a readability heuristic, not an optimality theorem.
The finite coefficient box is basis-dependent; exhausting it does not
exhaust all kernel vectors.

## 2. Recovering the full-adder program

Use the eight-row target Gram from XV, in row order a,b,c,s,h,p,k,m.
The partial term contains only a,b,c with all eight observed binary
signatures. The raw exact nullspace produces these equations:

$$
a+b=s+2h,\quad s+c=p+2k,\quad a+b+c=p+2m.
$$

These do suffice to reconstruct the graph, but the final relation
constructs majority by the general signature-cell rule. The sparse
search automatically finds the shorter relation $h+k=m$, from the
sum of the first two relations minus the third, divided by -2.
Both systems have the same rational span.

    >>> from lattice_filtration_equations.kernel_examples import *
    >>> ex = adder()
    >>> raw,sparse,control = ex.check()
    >>> raw.discovery.basis
    ((1, 1, 0, -1, -2, 0, 0, 0), (0, 0, 1, 1, 0, -1, -2, 0), (1, 1, 1, 0, 0, -1, 0, -2))
    >>> short = sparse.selected[0]
    >>> short.coefficients, short.weights, short.divisor, short.norm
    ((0, 0, 0, 0, 1, 0, 1, -1), (1, 1, -1), -2, 3)
    >>> short.verify(sparse.discovery.basis,ex.gram,1)
    True
    >>> [s.rule for s in raw.deduction.steps]
    ['carry', 'carry', 'signature']
    >>> [s.rule for s in sparse.deduction.steps]
    ['carry', 'carry', 'disjoint-union']
    >>> sparse.discovery.examined, sparse.discovery.exhausted
    (56, True)
    >>> context_equal(raw.result,sparse.result), context_equal(sparse.result,control.result)
    (True, True)

The discovered sparse premises expose the human-readable three-step
construction with actual re-rooted category terms (X-Y)+(Y-X),
X-(X-Y), and X+Y. The existing deduction engine checks local uniqueness,
actual edges, provenance and repair of the original exposed interfaces.
The final Gram is recomputed independently and compared entrywise.

    >>> sparse.metric_certificate().pullback()==((3,-2,-2),(-2,7,-1),(-2,-1,7))
    True
    >>> framed_gram(sparse.result,ex.rows,ex.columns)==ex.gram
    True

The typed map uses the discovered relation coefficient columns; its
pullback is independently predicted by the zero residuals and
regularizer. The graph expression is not a typed matrix composition.
The metric certificate is not a canonical-filtration certificate.

## 3. Row permutation and finite search budgets

A row permutation is a geometric coordinate permutation, not new
observations. The second adder uses order a,m,s,k,b,p,h,c. In that
order the raw basis couples too many unknowns to start the local
width-two deduction. A radius-two sparse search recovers the carry
relations and completes the same graph. No expected output relation
is supplied to the selection algorithm.

    >>> ex = adder(permuted=True)
    >>> raw,sparse,control = ex.check()
    >>> raw.status, len(raw.deduction.steps), sparse.status
    ('stalled', 0, 'verified')
    >>> [s.rule for s in sparse.deduction.steps]
    ['carry', 'carry', 'disjoint-union']
    >>> context_equal(sparse.result,control.result)
    True

At radius one a different sparse basis is selected. It gives a
different valid deduction program, illustrating that the same geometry
can expose alternative derivations.

    >>> narrow = ex.solve(radius=1)
    >>> narrow.status, context_equal(narrow.result,sparse.result)
    ('verified', True)
    >>> [s.rule for s in narrow.deduction.steps]==[s.rule for s in sparse.deduction.steps]
    False
    >>> zero = ex.solve(max_combinations=0)
    >>> zero.status, zero.discovery.examined, zero.discovery.exhausted
    ('stalled', 0, False)

Raw and sparse modes use the same local width and disable elimination
by default, to isolate basis selection. The example batch also reports
raw plus elimination as a separate control. Simultaneous binary
decoding is independent of the order of a spanning kernel basis.

## 4. Negative controls: sparse does not mean easier

The cyclic three-unknown system of XV has a Gram whose raw kernel
basis already exposes the single-row elimination relations. The
support-first selection instead prefers the shorter three cyclic
relations, which stall locally even though their simultaneous
solution is unique. Turning on exact elimination recovers it.

    >>> raw,sparse,control = cycle().check()
    >>> raw.status, sparse.status, control.status
    ('verified', 'stalled', 'verified')
    >>> cycle().solve(eliminate=True).status
    'verified'

This is an important counterexample to identifying low support with
good scheduling. A more sophisticated search may need to evaluate
premise availability and binary decodability, rather than only static
geometry. No universal improvement in search or speed is established.

Other controls include a copy family with a truncated combination
budget, a target with no kernel, a fractional binary obstruction,
a target with a valid kernel but a wrong full Gram, and a known
principal block incompatible with the observations.

    >>> [(ex.name,ex.check()[1].status) for ex in batch()]
    [('adder', 'verified'), ('permuted-adder', 'verified'), ('cycle', 'stalled'), ('copies', 'verified'), ('no-kernel', 'stalled'), ('fractional', 'infeasible'), ('same-kernel-wrong-gram', 'inconsistent_gram'), ('wrong-known-block', 'inconsistent_known_block')]
    >>> _,bad,_ = wrong_metric().check()
    >>> bad.deduction.verify(), bad.result is None
    (True, True)

A stalled program does not prove ambiguity or infeasibility.
The kernel can be insufficient even if the full Gram admits no
binary realization. Conversely if a unique kernel candidate fails
the full Gram, no realization exists in the declared binary frame:
any realization would satisfy the same kernel premises and hence
be that unique candidate. The same reasoning applies to a replayed
contradiction. The known principal block is checked before decoding.

## 5. Executable batch and verification scope

Run python -m lattice_filtration_equations.kernel_examples for eight
examples, each reporting raw and sparse programs, relation certificates,
local steps and independent simultaneous control. The raw plus
elimination control is printed for both adders and the cyclic example.
Combination counts include duplicates and exclude exact rank tests.
Local pattern counts include ambiguous and infeasible attempts but
exclude basis enumeration, formula synthesis and verification.
Simultaneous pattern counts measure a different part of the work.
These are not runtime or memory benchmarks.

Lean proves the recovered carry-union relation from the raw basis,
its converse, and the division of a certified zero integer multiple.
It does not formalize the matrix nullspace search or its scheduling.
The Python checks retain exact geometry, rational spanning, integer
provenance, category graph interfaces, independent full-Gram checking
and typed isometry as separate obligations.


## 6. Overcomplete relation pool as a scheduling control

Rather than discard all dependent vectors, retain every certified
candidate in the finite pool, sorted by the same support/length key.
The local scheduler reevaluates availability after each deduction.
This retains the raw spanning basis and all discovered alternatives.
In particular, the cyclic control can now use a single-row
elimination relation that static sparse selection discarded, without
invoking the separate elimination fallback.

    >>> ex = cycle()
    >>> raw,sparse,control = ex.check()
    >>> pool = ex.solve("pool")
    >>> sparse.status, pool.status, context_equal(pool.result,control.result)
    ('stalled', 'verified', True)
    >>> len(pool.selected)>len(pool.metric_basis)
    True
    >>> pool.metric_certificate().is_isometric_embedding
    True

The redundant pool is a set of valid constraints, not a basis of a
positive-definite relation sublattice. Its joint Gram would be
singular. For the typed certificate select the independent sparse
basis separately, using the full verified frame metric. This keeps
the geometric inclusion distinct from the proof's premise inventory.

The executable batch prints a pool control on both adders and the
cyclic example. It uses the same discovered finite pool, local width
and no-elimination setting as static sparse selection. The pool may
perform extra local tests, and its fixed ordering may choose different
valid constructions. No assertion of optimal scheduling is made.

**Python example source:** [`kernel_examples.py`](../src/lattice_filtration_equations/kernel_examples.py)
