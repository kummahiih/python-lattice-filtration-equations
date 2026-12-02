# Equality saturation, first implementation

Version 0.3.0 adds a small pure-Python e-graph, congruence closure, bounded
rule saturation, and minimum additive tree-cost extraction. It uses
the existing category-equation library for all semantic checks and the
existing lattice candidate generator for optional geometric rules.

## Scope and invariants

The first engine accepts ordinary nonempty C leaves and binary addition
and multiplication, with one connector. It explicitly rejects identity,
zero, discard, and category-valued atoms. This restriction matters:
special identity and zero behavior in the reference implementation is
not assumed to be substitutable under arbitrary contexts.

In the supported fragment each expression has sinks S, sources T, and
edge set E. Addition takes componentwise union. Multiplication has sinks
of the left operand, sources of the right operand, and the union of both
edge sets with the Cartesian product T_left x S_right. Consequently
equality of these three components is a congruence for both operations.
The engine verifies the complete upstream graph semantics for every
class merge and during extraction. Connector callbacks are not executed.

E-nodes are structural keys: (C, frozenset of atoms), or (operator,
ordered child e-class IDs). Equal graph semantics alone do not automatically
merge syntactically different terms. A union-find structure tracks classes;
rebuild canonicalizes child IDs and repeatedly merges congruent parent
nodes. The representatives are actual finite category terms. The node
budget counts cumulative node insertions, including nodes later removed
during congruence rebuild.

## Worked congruence example

    >>> from category_equations import from_operator
    >>> from lattice_filtration_equations import EGraph, saturate
    >>> connect = lambda a, b: None
    >>> I, O, C = from_operator(connect)
    >>> g = EGraph(connect)
    >>> a, b = C(1)+C(2), C(1,2)
    >>> x, y = g.add(a), g.add(b)
    >>> x == y
    False
    >>> p, q = g.add(a*C(3)), g.add(b*C(3))
    >>> g.find(p) == g.find(q)
    False
    >>> g.union(x, y, "combine-adders")
    True
    >>> g.rebuild()
    >>> g.find(p) == g.find(q)
    True
    >>> print(g.extract(p).expression)
    C(1, 2) * C(3)
    >>> g.extract(p).cost
    4

The child union implies the parent union without enumerating every
substitution. The cost of a C leaf is its number of atoms; a binary
operator costs 1 plus both child costs. Fixed-point relaxation extracts
the minimum additive tree cost among represented expressions. Positive
costs prevent cyclic e-classes from giving spurious cheaper solutions.
This is not a shared-DAG cost or a guarantee of global optimality over
unexplored expressions.

## Lattice-guided rules and controls

The ordinary rules include addition commutation/idempotence, adder
combination, association, and factoring equal left/right operands.
They are applied to concrete e-node instantiations using the cheapest
known child representatives, not exhaustive pattern e-matching.
The geometry rule proposes complete row-star factorizations of a
subexpression when its canonical rank-two filtration exposes a difference
line. The direct intersection mode uses the same candidate constructor
without the lattice filter. The plain mode applies only ordinary rules.

    >>> a = C("a")*C(1,2,3,4,5,6,7) + C("b")*C(1,2,3,4,5,6,8)
    >>> r = saturate(a, mode="lattice", max_rounds=2)
    >>> r.expression == C("a","b")*C(1,2,3,4,5,6)+C("a")*C(7)+C("b")*C(8)
    True
    >>> r.original_cost, r.cost
    (19, 17)
    >>> r.verify()
    True
    >>> any(w.rule == "lattice-factor" for w in r.witnesses)
    True

The returned witness log records successful class unions with concrete
before/after terms and a rule name, followed by a full-expression
extraction certificate. Each can be checked using upstream graph equality.
It is an auditable set of equivalence steps, not a linear elementary
rewrite proof from the input to the output; such a proof reconstruction
is future work.

    >>> for w in r.witnesses:
    ...     assert w.verify()
    >>> r.witnesses[-1].rule
    'extraction'
    >>> r.witnesses[-1].before == a
    True

Congruence allows independently discovered subexpression factorizations
to be combined during extraction:

    >>> b = C("c")*C(11,12,13,14,15,16,17) + C("d")*C(11,12,13,14,15,16,18)
    >>> combined = saturate(a+b, max_rounds=3, max_nodes=1000)
    >>> combined.cost <= 1 + r.cost + saturate(b, max_rounds=2).cost
    True
    >>> combined.verify()
    True

The engine reports rounds, current and cumulative e-node counts, e-class
counts, proposed rewrites, lattice proposals and its stopping reason.
A fixed point means no new nodes/unions in this concrete-matching
algorithm; it is not complete equality saturation of all valid terms.
A node budget stops the search and returns a verified best-so-far result
unless the input itself exceeds the budget. A round budget is also
supported. Geometry proposals are cached by semantic term equality
because the pair rule depends only on the underlying graph, not syntax.

## Remaining research

The rank-two lattice filter selects a subset of pairwise intersection
proposals. No speedup is established by this prototype. Benchmark all
three modes and the upstream search at comparable final costs and
budgets. Then investigate higher-order short relations, certified
higher-rank filtration, complete e-matching, worklist rebuilding,
bitset semantic checks, and extraction with sharing. Extend the
supported grammar only after proving the corresponding congruence
invariants and adding regression tests.
