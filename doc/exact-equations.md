# XXVIII. Repeated variables and exact category equations

Work in the finite balanced Karoubi category and its free-zero
quantaloid from [XXV](hom-enrichment.md). The product and contextual
order are the original category operations on ordinary states.
Formal zero is an additional element, not C() or literal O.
All equations are typed, with fixed right-hand targets. No
geometric, metric or typed-linear-map equality is asserted.

## 1. Square inequalities and root intervals

Write an ordinary endomorphism x=(S,T,E,p). Its actual square is
(S,T,E union T times S,p). Hence x*x <= h iff x <= h and the
rectangle T times S is contained in the edges of h. A formal-zero
x always satisfies an upper inequality; a formal-zero target
admits no ordinary x. The additional ordinary condition consists
precisely of incompatible left/right pairs for missing edges.

The square is an extensive, monotone, idempotent closure (XXIII).
If x*x=h then h*h=h; conversely every idempotent h is its own
root. For an ordinary h=(S,T,E,p) at object e=(J,K,G,t),
put R=T times S. A root must have exactly the boundaries S,T
and flag p. Its edge set D must obey

    (E minus R) union G union (K times S) union (T times J)
       contained in D contained in E.

If R is not contained in E, no root exists. Otherwise all
edges of the displayed lower bound are in E by the typed
fixed-point conditions for h. The least such D defines a
typed ordinary arrow m by XXIV's hom characterization; all
other choices in that edge interval also define typed arrows.
Their squares have exactly E, proving that the entire root
fiber is the interval [m,h]. In particular the number of roots
is 2 to the power of the number of edges of E absent from m.
This statement also handles the formal-zero target, whose only
root is formal zero. With additional interval constraints the
root fiber is the intersection of two intervals (possibly empty).

    >>> from lattice_filtration_equations.exact_equations_examples import two_label_roots
    >>> lo,hi,r = two_label_roots()
    >>> len(r.solutions),len(lo.ordinary.state.edges),len(hi.ordinary.state.edges)
    (16, 0, 4)
    >>> r.extrema(minimal=True)==((lo,),) and r.extrema()==((hi,),)
    True

The example has both ordinary boundaries equal to the full
two-label frame and no passing flag; its square adds all four
edges. The least root has no frozen edges. This is not a
claim that it has minimum upstream syntax cost.

A square inequality need not have a greatest solution.
In End(C(I)) on one label, choose h with both boundaries x
but no edge and no passing flag, and require x to be ordinary.
The cap contains four boundary choices; the full pair would
generate the forbidden loop. Exactly three choices are
feasible, and the two one-sided boundary states are incomparable
maximal solutions. No exact root exists since h is not idempotent.

    >>> from lattice_filtration_equations.exact_equations_examples import square_obstruction
    >>> f,r,h = square_obstruction()
    >>> len(r.solutions),len(r.extrema())
    (3, 2)
    >>> left,right = (0,("left","x")),(0,("right","x"))
    >>> y,n,trace,bad = f.propagate(yes={left})
    >>> bad is None and right in n
    True
    >>> f.propagate(yes={left,right})[3] is not None
    True

## 2. A finite Boolean reduction, including repeated variables

Use the lifted ideal representation of XXVII: each ordinary
arrow has PRESENT and the optional dependency bits of XXV.
Formal zero is the empty ideal. Give each variable its own
indexed generator atoms (i,k), restricted to the upper cap.
Force the atoms of its lower bound. Add implications from every
optional bit to PRESENT and to each prerequisite. If a forced
atom is absent from the cap the interval is impossible.

For a constraint a*b <= h, compile principal-generator products
exactly as in XXVII. Each forbidden pair yields a negative
clause: the two generators cannot both be selected. For equality,
for every output bit of h (including PRESENT), add a positive
cover requirement: at least one of its supporting pairs must
be selected. These are disjunctions of conjunctions of at most
two atoms. Fixed operand generators are true and disappear from
the clauses; a fixed forbidden pair becomes an empty conflict.
If both operands refer to the same unknown, identify atoms from
their two occurrences. A diagonal conflict becomes a single
forbidden atom; off-diagonal conflicts prohibit selecting both.
A diagonal supporting pair becomes one positive requirement.
An empty support pair means the bit is supplied unconditionally.
An empty set of supports means the output bit cannot be supplied.

**Equivalence.** A typed solution yields precisely one Boolean
assignment satisfying all implications, forced bits, conflicts
and covers. Conversely every satisfying assignment is an ideal
inside each interval, and thus decodes to precisely one typed
arrow tuple. By the actual principal-product join expansion,
a selected conflicting pair is equivalent to an output
exceeding the bound; no selected conflict is equivalent to
the upper inequality. Under that condition, equality holds
exactly when every required output bit is covered. Substitution
of fixed and repeated operands preserves this logical equivalence.
The proof includes empty joins; formal-zero targets have no
cover requirements, so an upper bound of formal zero is exact.
It uses no distributivity of multiplication over meets.

## 3. Propagation and bounded complete search

The compiler retains each originating equation index and the
forbidden output bits or required output bit. Propagation repeats:

* A selected trigger selects its prerequisites; an excluded
  prerequisite excludes its triggers.
* If all atoms of a forbidden pair are selected, the constraint
  fails; if just one is missing, exclude it.
* Remove output supports containing an excluded atom. If none
  remains, report the uncovered bit. Every atom common to all
  surviving supports is required.

These rules preserve every possible completion; a contradiction
proves impossibility under the observations. They terminate
because the selected and excluded sets only grow. They are not
claimed to decide arbitrary exact systems without branching.
A surviving support can itself be chosen as a positive observation;
propagation then closes all its prerequisites and excludes conflicts.

For upper-only constraints, feasibility with positive/negative
observations is decided by the least prerequisite closure of
the positive bits: no extension can repair a conflict or an
excluded required bit, and if the closure fits, it is itself
a solution. Greedily try adding each remaining atom and its
prerequisites. A failed trial stays impossible under later
increases. The result is maximal relative to the observations,
not necessarily greatest. Every maximal solution can be reached
by supplying its ideal as the positive observation; the complete
search can instead enumerate all maxima without knowing them.

For exact constraints, branch on one undecided atom, both
selected and excluded. Propagate at each node, reject contradictions,
and emit only complete assignments that replay against actual
typed category operations. The two branches partition every
completion. Induction on the remaining undecided atoms proves
soundness and completeness if the finite search stack is exhausted.
The explicit node budget counts visited nodes, not time or
upstream expression operations; a truncated result is marked
incomplete and cannot certify global extrema. No general
polynomial complexity or speedup claim is made.

## 4. Incomparable minimal simultaneous exact solutions

On one label in End(C(I)), let z=C() and let h have only the
frozen loop (both ordinary boundaries empty, nonpassing).
Restrict x,y,w to [z,h]. On these ordinary arrows, composition
is edge union. Impose x*y=h and y*w=h.

The first equation needs either x or y to contain the loop;
the second needs either y or w. There are exactly five solutions:
four with y=h, and one with y=z and x=w=h. The greatest is
(h,h,h), while the two incomparable minimal solutions are
(z,h,z) and (h,z,h). No least solution exists. If y is observed
to lack the edge, both other variables must supply it.

    >>> from lattice_filtration_equations.exact_equations_examples import shared_cover
    >>> f,r,z,h = shared_cover()
    >>> len(r.solutions),len(r.extrema(minimal=True))
    (5, 2)
    >>> set(r.extrema(minimal=True))=={(z,h,z),(h,z,h)}
    True
    >>> y,n,trace,bad = f.propagate(no={(1,("edge","x","x"))})
    >>> bad is None and {(0,("edge","x","x")),(2,("edge","x","x"))}<=y
    True
    >>> f.propagate(no={(0,("edge","x","x")),(1,("edge","x","x"))})[3] is not None
    True
    >>> f.search(budget=0).complete
    False

Minimal means no strictly smaller solution in the componentwise
contextual order. It does not mean least expression cost or
fewest selected bits; the two minimal tuples even use different
numbers of loop occurrences. This example separates a greatest
solution from a least solution, and a least solution from the
existence of several minimal solutions.

## 5. Verification and limits

Run python -m lattice_filtration_equations.exact_equations_examples.
The singleton control builds the actual upstream product table
and independently determines endomorphism homs by fixed points.
It compares every square target with all ordinary and formal-zero
candidates, with the explicit root interval, the Boolean search,
and the upper-only maxima. The independent Boolean-state model
predicts 70 typed square queries, 570 candidates, 245 feasible
inequality candidates, 70 exact roots across all targets,
68 queries with roots, 2 queries with multiple roots and 2
queries with multiple inequality maxima. Regression asserts all
these counts using actual expressions. Separate tests check the
two-label root interval, shared exact alternatives, empty-frame
diagonal conflicts, fixed operands, infeasible intervals and budget.

Lean proves the square inequality equivalence in the graph model,
idempotence of typed squares, the interval implication for typed
roots, and the repeated two-generator four-product law. The
explicit least-root construction and complete finite Boolean
solver proof are mathematical arguments, not a fully mechanized
Python correspondence or SAT certification. The upstream algebra
and dependency pins remain unchanged.

**Python example source:** [`exact_equations_examples.py`](../src/lattice_filtration_equations/exact_equations_examples.py)
