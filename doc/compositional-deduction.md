# XV. Compositional deduction: a tested category-equation batch

XIV deduced an unknown neighborhood from one exact relation. Here the
output of one deduction is a premise of the next. The underlying category
algebra is unchanged. The solver takes a partial term, a finite labeled
row/column frame, named unknown rows, and exact integral incidence
relations (with optional named signed residuals). It returns actual
category expressions and a replayable derivation, or an explicit failure
status. Completion adds edges; it is **not** an equality rewrite of the
incomplete graph.

## 1. Two balanced deductions

Start with the observed stars A=xy, B=zw, C=xz, G=yz and relations

$$
a+b=c+d,\quad d+c=g+e.
$$

These equations refer to binary memberships at each destination, not
category addition. In a balanced relation the inferred star uses the
XIV formula ((P+Q)-R)+(P-(P-Q)), re-rooting all three inputs at the
new row. Check the first result before using it in the second.

    >>> from lattice_filtration_equations.deduction_examples import *
    >>> ex = balanced_chain()
    >>> d,c = ex.check()
    >>> [s.rule for s in d.steps]
    ['balanced', 'balanced']
    >>> [s.inferred for s in d.steps]
    [(('d', ('y', 'w')),), (('e', ('x', 'w')),)]
    >>> d.verify(), context_equal(d.result,c.result)
    (True, True)

Each step adds its inferred star to the original accumulated expression,
then restores the exposed ports by subtracting or adding edge-free terms
C(S)*O and O*C(T). The input has a literal I atom, terminated sources,
and an unrelated residual edge. Those survive the derivation. An empty
row is a known zero neighborhood, not an absent premise.

## 2. A full adder from three known neighborhoods

Let the eight destination labels 000 through 111 represent all input
incidence signatures of three arbitrary observed sets A,B,C. Supply the
three relations

$$
a+b=s+2h,\quad s+c=p+2k,\quad h+k=m.
$$

First recover S as the symmetric difference and H as the intersection.
Then combine S with C to obtain P and K. Finally H and K are disjoint:
if h=1 then a=b=1 and s=0, hence k=0. Their disjoint union gives M.
For each newly inferred row, re-root the two observed stars as X,Y.
The actual category constructions are

    (X-Y)+(Y-X)     # exclusive bit
    X-(X-Y)         # carry bit
    X+Y             # disjoint union of the carries

The relation scheduler discovers the order even when the premises
are supplied in reverse dependency order.

    >>> ex = full_adder()
    >>> d,c = ex.check()
    >>> [s.rule for s in d.steps]
    ['carry', 'carry', 'disjoint-union']
    >>> [s.premise.weights for s in d.steps]
    [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
    >>> d.steps[-1].inferred
    (('m', ('011', '101', '110', '111')),)
    >>> d.steps[1].inferred[0]
    ('p', ('001', '010', '100', '111'))
    >>> d.verify(), c.verify()
    (True, True)

P is parity, M is majority. Adding the first two arithmetic relations
and twice the third eliminates the intermediate variables:

$$
a+b+c=p+2m.
$$

This is a deduction about membership arithmetic; the category terms
were constructed with the original union and discard operators. The
full adder is a worked mathematical example, not a claim that arbitrary
category multiplication is Boolean arithmetic.

### The geometric return path

Stack the three original relation vectors as rows of T and the named
residuals as rows of E. With adjacency A of the completed labeled graph,
the constraint is TA=E. For the regularized frame Gram G=AA^T+rI,

$$
TGT^T=EE^T+rTT^T.
$$

The independent metric prediction on the right is compared to the
typed pullback on the left using LatticeMap with coefficient columns
T^T. For the full adder all residuals vanish. Its three relations are
independent, so this is a positive-rank isometric inclusion.

    >>> mapping = relation_block(d)
    >>> mapping.pullback()==((3,-2,-2),(-2,7,-1),(-2,-1,7))
    True
    >>> mapping.is_isometric_embedding
    True

The separately supplied full-adder Gram (counts over the eight input
signatures) also recovers the unknown rows via XIV's Gram kernel solver.
The sequential derivation is a human-readable alternative to simultaneous
binary decoding; both are independently compared as actual category terms.

    >>> gd = complete_from_gram(ex.term,ex.rows,ex.columns,ex.unknown,adder_gram())
    >>> gd.status, context_equal(gd.result,d.result)
    ('verified', True)
    >>> framed_gram(d.result,ex.rows,ex.columns)==adder_gram()
    True

No canonical filtration or graph-equality-implies-isometry claim is made.
Dependent relation families cannot define the positive-rank relation
inclusion used by this helper.

## 3. Cyclic relations need exact elimination

Suppose the observed neighborhoods A=xy, B=yz, C=xz obey

$$
d+e=a,\quad e+f=b,\quad d+f=c.
$$

Each individual relation leaves two possibilities at some column.
A local-only scheduler therefore stalls. But elimination gives

$$
2d=a-b+c,\quad 2e=a+b-c,\quad 2f=-a+b+c.
$$

Every reduced relation stores its integer combination of original
premises, including the signed residual. Only unknown columns are
pivots; no known incidence constraints are discarded. The first
formula selects the cell A and C and not B; the subsequent steps use
the newly known rows. The derived category stars use only C, + and -
on known neighborhoods and the explicit frame, not hidden output rows.

    >>> local,control = cyclic_system(eliminate=False).check()
    >>> local.status, control.status, len(local.steps)
    ('stalled', 'unique', 0)
    >>> d,c = cyclic_system().check()
    >>> d.steps[0].premise.coefficients
    (-1, 1, -1, 2, 0, 0)
    >>> d.steps[0].premise.weights
    (-1, 1, -1)
    >>> tuple(x for s in d.steps for x in s.inferred)
    (('d', ('x',)), ('e', ('y',)), ('f', ('z',)))
    >>> d.verify()
    True

The fallback is exact rational row reduction with integral provenance.
It does not claim a complete Boolean reasoning algorithm. The general
signature rule uses a union of occupied cells of known membership
bits and supplied residual classes. Each cell is constructed as the
residual class minus the union of mismatching known stars/complements,
relative to the declared column universe. The actual term is checked
against the independent local integer decoder.

## 4. Negative and boundary examples

Stalling and ambiguity are different. The simultaneous solver is a
bounded exhaustive control, not a synonym for the local search. In
a=d+e with A=xy, there are four labeled completions. No guess is returned.
For the cyclic example above there is exactly one, despite local stalling.

    >>> d,c = ambiguous().check()
    >>> d.status, c.status, c.count, d.result is None
    ('stalled', 'ambiguous', 4, True)

A contradiction can occur after valid local steps: a=d, d=e, e=0
with A nonempty. Both intermediate deductions are forced by their
premises, but the complete system has no solution. The prefix is retained
for explanation; the result is withheld and the conflict is replayed.

    >>> d,c = contradiction().check()
    >>> d.status, len(d.steps), d.verify_prefix(), d.verify_conflict()
    ('infeasible', 2, True, True)
    >>> d.result is None, c.count
    (True, 0)

Named signed residuals can create new incidences and resolve an empty
row. The next step uses that empty row as a known premise. Ports are
preserved even for columns that were not initially exposed.

    >>> d,c = residual_chain().check()
    >>> [s.inferred for s in d.steps]
    [(('d', ('y',)),), (('e', ()),), (('f', ('z',)),)]
    >>> 'e' in d.steps[-1].known_before
    True
    >>> relation_block(d,3).is_isometric_embedding
    True

## 5. A longer chain and a width limit

Ten unknown copies of a known two-destination neighborhood require
only one unknown bit per step. With a one-bit local width, the
sequential method does not enumerate the 1024 joint patterns at each
of the three columns. This is a combinatorial work count, not a
runtime comparison.

    >>> d,c = copy_chain().check()
    >>> len(d.steps), d.pattern_tests, c.pattern_tests
    (10, 60, 3072)

On the other hand, one weighted relation involving three unknown
bits stalls at local width two, even though its binary solution is
unique. Raising the local width to three resolves it.

    >>> ex = bounded_binary()
    >>> d,c = ex.check()
    >>> d.status, c.status, c.count
    ('stalled', 'unique', 1)
    >>> deduce(ex.term,ex.rows,ex.columns,ex.unknown,ex.relations,max_local_unknown=3).verify()
    True

## 6. Run the entire batch

    >>> [(ex.name,ex.check()[0].status) for ex in batch()]
    [('balanced-chain', 'unique'), ('full-adder', 'unique'), ('cycle-eliminated', 'unique'), ('cycle-local-only', 'stalled'), ('ambiguous', 'stalled'), ('late-contradiction', 'infeasible'), ('residual-empty-row', 'unique'), ('copy-chain', 'unique'), ('width-limited', 'stalled')]

Run python -m lattice_filtration_equations.deduction_examples to print
each actual term, arithmetic premise, combination weights, derived
stars, inferred neighborhoods, and local/global pattern counts.

The local count includes failed and ambiguous local decoding attempts,
but excludes row reduction, formula synthesis and verification. It
does not measure runtime, memory or expression complexity. No
speedup is claimed. Ordinary saturation and upstream simplification
preserve existing edges and cannot perform completion; their XIII
matched comparisons remain separate. The proof checker replays every
local unique completion, verifies provenance, checks actual stars and
boundary repair, and checks all original constraints at the end.
For a contradiction it replays the forced prefix and checks the
failing premise. A stalled prefix proves neither impossibility nor
multiple full-Gram realizations. Lean checks the composed binary
adder, cyclic elimination identities and composition of repaired graph
additions, not the Python scheduler or general matrix elimination.

**Python example source:** [`deduction_examples.py`](../src/lattice_filtration_equations/deduction_examples.py)
