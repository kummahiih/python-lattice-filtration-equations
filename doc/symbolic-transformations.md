# Worked examples VIII: derivations with typed symbolic maps

The [typed diagram layer](transformation-calculus.md) checked maps after
graph rewriting. This collection adds a separate symbolic language and
bounded semantic-class e-graph for the maps themselves. The existing
category-equations C, I, O, +, *, - and their graph equality are unchanged.

## 37. Represent a transformation before multiplying matrices

A MapExpr is immutable syntax with named map leaves and typed identities,
composition, linear sum, inverse and dual. Composition f.then(g) means
first f, then g. Evaluation gives an exact LatticeMap and is cached per
expression. Inversion is restricted to structurally certified integral
isomorphisms (unimodular leaves, identities and invertible compositions,
inverses and duals). We do not infer invertibility of a sum.

    >>> from lattice_filtration_equations.symbolic_examples import cancellation_example
    >>> from lattice_filtration_equations.symbolic_maps import prove_equal
    >>> expr,target=cancellation_example()
    >>> print(expr)
    ((inv(b) ; b) ; (inv(b) ; q))
    >>> print(target)
    (inv(b) ; q)
    >>> prove_equal(expr,target)
    True

The discovered collective line supplies the adapted basis b and its
quotient q from the preceding example. The extra round-trip change of
basis is redundant. These two expressions need not have the same
category graph. Their composed typed maps are exactly equal.

## 38. Automatically derive a smaller expression

    >>> from lattice_filtration_equations.transformation_egraph import solve_maps
    >>> r=solve_maps(expr)
    >>> print(r.expression)
    (inv(b) ; q)
    >>> r.original_cost,r.cost
    (9, 4)
    >>> r.verify()
    True
    >>> any(w.rule=="inverse-left" for w in r.witnesses)
    True

The solver retains checked local witnesses. Here the inverse-left rule
recognizes inv(b);b as id(L); identity-left then removes that identity
from the following composition. Concrete representative matching and
congruence extraction can combine local alternatives.

    >>> from lattice_filtration_equations.symbolic_maps import identity
    >>> b=expr.args[0].args[1]
    >>> print(b.inverse().then(b))
    (inv(b) ; b)
    >>> print(identity(b.target))
    id(L)
    >>> prove_equal(b.inverse().then(b),identity(b.target))
    True

The exact typed matrix (including named source and target metrics)
is the e-class key, and enodes are interned by operation and child
class IDs. Insertion checks exact matrices. Equal child classes imply
equal parent maps for admitted operations. The extractor relaxes
positive additive costs over the enodes. Each class keeps its cheapest
expression and, when available, its cheapest expression with a
structural certificate of invertibility. Composition and duality
propagate these certificates. An inverse always uses a certified child.

The costs refer to the current graph. The solver matches concrete
representatives, so it can miss rewrites outside that search. Each
witness checks one equality, including a final check between the input
and the extracted expression.

The initial syntax is added before saturation, so an input larger
than the node budget raises MapBudgetExceeded. Later exhaustion stops
with a verified best available expression. The ordinary graph e-graph
is not modified.

## 39. Factor a linear combination

    >>> from lattice_filtration_equations.symbolic_examples import collective_derivation
    >>> m,f,adapted,expansion=collective_derivation()
    >>> print(f)
    (f1 + f2 + f3)
    >>> print(adapted)
    (i ; b)
    >>> prove_equal(f,adapted)
    True

The two maps from W to L are equal: a collective sum, and inclusion
into the adapted basis followed by a change of basis. Put both into
one semantic class and choose how to describe it.

    >>> from lattice_filtration_equations.transformation_egraph import TransformationEGraph
    >>> graph=TransformationEGraph()
    >>> c=graph.add(f)
    >>> graph.add(adapted)==c
    True
    >>> print(graph.extract(c))
    (i ; b)

This shorter form is not necessarily the most explanatory one: the
sum explicitly exposes cancellation between the components. Preserve
both representations as named, checked alternatives.

For a separate distributivity example, use the inverse basis change
as a common final map:

    >>> from lattice_filtration_equations.symbolic_maps import atom,linear_sum
    >>> inv=atom("b",m.basis_change).inverse()
    >>> expanded=linear_sum(*(a.then(inv) for a in f.args))
    >>> r=solve_maps(expanded,objective="factored")
    >>> print(r.expression)
    ((f1 + f2 + f3) ; inv(b))
    >>> r.verify()
    True

Compact counts leaf and operation occurrences (a sum of n terms has
n-1 addition costs). Factored doubles the composition cost to favor
common factors. These are heuristics, not validated human-readability
metrics. Neither objective replaces the user's choice of explanation.

For example, consider two descriptions of the same map between
rank-one lattices. The sum has coefficient 2 + (−1) = 1. The path
through A has coefficient 1 × 1 = 1. Only the path supplies a
structural certificate for inversion.

    >>> from lattice_filtration_equations.transformations import Lattice, LatticeMap
    >>> X,A,Y = (Lattice(name, ((1,),)) for name in "XAY")
    >>> total = atom("p", LatticeMap(X,Y,((2,),))) + atom("q", LatticeMap(X,Y,((-1,),)))
    >>> path = atom("a", LatticeMap(X,A,((1,),))).then(atom("b", LatticeMap(A,Y,((1,),))))
    >>> graph = TransformationEGraph()
    >>> forward = graph.add(total)
    >>> backward = graph.add(path.inverse())
    >>> graph.add(path) == forward
    True
    >>> print(graph.extract(forward, "factored"))
    (p + q)
    >>> print(graph.extract(backward, "factored"))
    inv((a ; b))

## 40. Expose why a collective lattice is short

The metric of f is the pullback $f^TGf$. The expansion keeps diagonal
and paired cross terms with their symbolic operands and exact matrices.
For three components it has three diagonal and three symmetrized
cross contributions.

    >>> for term in expansion.diagonal+expansion.cross:
    ...     print(str(term))
    (f1)^T G (f1)
    (f2)^T G (f2)
    (f3)^T G (f3)
    (f1)^T G (f2) + (f2)^T G (f1)
    (f1)^T G (f3) + (f3)^T G (f1)
    (f2)^T G (f3) + (f3)^T G (f2)
    >>> diag,cross,total=expansion.multiples_of(((2,1),(1,2)))
    >>> tuple(map(int,diag)),tuple(map(int,cross)),int(total)
    ((16, 5, 10), (-10, -22, 2), 1)
    >>> sum(diag),sum(cross),total
    (Fraction(31, 1), Fraction(-30, 1), Fraction(1, 1))
    >>> expansion.verify()
    True

Thus the symbolic derivation is

$$
\begin{aligned}
f^TGf&=(16+5+10)H+(-10-22+2)H\cr 
&=31H-30H=H.
\end{aligned}
$$

The full matrix computation independently verifies the expanded metric,
including repeated operands. Scalar grouping is optional: it rejects
contributions that are not multiples of the supplied reference Gram.
The geometric certificate from the earlier example proves that W is
the first canonical stage; this derivation explains its metric, not
canonicity on its own.

## 41. Move duality through composition and linear sums

    >>> from lattice_filtration_equations.transformation_rules import proposals
    >>> name,distributed=next((n,t) for n,t in proposals(f.dual()) if n=="dual-sum")
    >>> print(distributed)
    (dual(f1) + dual(f2) + dual(f3))
    >>> prove_equal(f.dual(),distributed)
    True
    >>> name,reversed_map=next((n,t) for n,t in proposals(adapted.dual()) if n=="dual-composition")
    >>> print(reversed_map)
    (dual(b) ; dual(i))
    >>> prove_equal(adapted.dual(),reversed_map)
    True

The dual uses transpose in dual bases, not the metric adjoint.
Double dual is deliberately not rewritten to the original object:
L and Ldd have distinct labels in the current type model. An explicit
bidual identification would be necessary.

## 42. Successive quotients

For saturated nested coordinate prefixes, taking the quotient twice
and taking the larger quotient directly give the same metric and
coefficient map in the compatible remaining bases. This follows by
successive orthogonal projections and is checked here exactly.

    >>> from lattice_filtration_equations.symbolic_examples import quotient_composition_example
    >>> f,p,certificates=quotient_composition_example()
    >>> print(f)
    (q1 ; q2)
    >>> print(p)
    p
    >>> prove_equal(f,p)
    True
    >>> all(q.verify() for q in certificates)
    True
    >>> graph=TransformationEGraph()
    >>> graph.add(f)==graph.add(p)
    True

The direct quotient is supplied as a certified alternative; this version
does not invent arbitrary quotient maps or assume equality between
unrelated bases. General successive quotients require the induced
isometry between their coordinate representations.

## Run

    python -m lattice_filtration_equations.symbolic_examples

The symbolic layer evaluates exact matrices during enode insertion,
so this experiment does not yet defer all expensive calculations and
makes no runtime speedup claim. It is a typed, bounded solver alongside
the original graph algebra, not a replacement for it.

**Python example source:** [`symbolic_examples.py`](../src/lattice_filtration_equations/symbolic_examples.py)
