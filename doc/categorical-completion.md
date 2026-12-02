# XXIII. Idempotents, categorical completion and cospans

This chapter develops the intrinsic category theory of the actual
balanced algebra of XXII. No Gram computations are needed for these
theorems. Fix a finite ordinary label universe V and one connector.
Write a balanced contextual state as a=(S,T,E,p). All the states and
multiplications below are realized by the original category expressions.

## 1. Classification and closure of idempotents

The multiplication law of XXII gives

$$
a^2=(S,T,E\cup(T\times S),p).
$$

Thus a is idempotent if and only if $T\times S\subseteq E$.
This holds for both pass-through flags. The square is itself idempotent.
If an idempotent b is above a in the refinement order, then its edge
set contains E and the rectangle of a, since its boundaries contain
those of a. Hence a squared is the least idempotent above a. In
particular squaring is an extensive, monotone, idempotent closure
operator and is left adjoint to the inclusion of the idempotent
subposet. This is an actual category multiplication, not a transitive
closure of a graph.

    >>> from lattice_filtration_equations.categorical_completion import *
    >>> f = Frame(tuple("ab"))
    >>> a = f.C("a")*f.C("b")
    >>> idempotent(f.state(a))
    False
    >>> e = least_idempotent(f,a)
    >>> idempotent(f.state(e)), f.state(e).edges=={('a','b'),('b','a')}
    (True, True)

For the edge set above compare as a set rather than its printed
order; the expression square adds exactly the back-connection.
The examples and tests use the actual connector state, not the
printed equation.

## 2. The full Karoubi category of the balanced monoid

The Karoubi envelope of a monoid has idempotents as objects and
arrows m:e to f precisely when e*m=m=m*f. Composition is the
original associative multiplication, the identity at e is e.
Write e=(S,T,E,p), f=(U,W,F,q), m=(X,Y,H,r).
The actual product formula gives the complete hom criterion:

- r is at most both p and q.
- S is contained in X, with equality if p is false.
- W is contained in Y, with equality if q is false.
- If r is true, T is contained in Y and U is contained in X.
- H contains E, F, the rectangle T times X and the rectangle Y times U.

These conditions are necessary and sufficient, by comparing all
four components of the two fixed-point equations. They are checked
independently against upstream products on every singleton state.

For isomorphisms the criterion simplifies further. If m and n are
mutual inverses between e,f, then the edge sets of both arrows contain
E and F. The products m*n=e and n*m=f imply that all four edge sets
are equal. Their flags are the conjunction of the arrow flags, so
the object flags agree. If the common flag is true, both arrow flags
are true; the two products have identical boundary unions. Thus the
two objects coincide. If the common flag is false, any two objects
with equal edge sets are isomorphic: the arrows are

$$
m=(S,W,E,0),\qquad n=(U,T,E,0).
$$

The added rectangles are already contained in E by idempotence
of the source and target. This proves the full isomorphism
classification, not just a sufficient construction. For nonpassing
objects choose the canonical representative with empty boundaries
and the same edge set. Passing objects have no other isomorphic
object; we do not claim that all arrows between passing objects
are identities.

    >>> x = KaroubiObject(f,f.state(e))
    >>> y = KaroubiObject(f,State(frozenset(),frozenset(),x.state.edges))
    >>> r,s = iso_pair(x,y)
    >>> r.then(s)==x.identity and s.then(r)==y.identity
    True
    >>> p = KaroubiObject(f,State(x.state.sinks,x.state.sources,x.state.edges,True))
    >>> q = KaroubiObject(f,State(y.state.sinks,y.state.sources,y.state.edges,True))
    >>> isomorphic(p,q), isomorphic(x,p)
    (False, False)

Any idempotent endomorphism m in the Karoubi envelope splits
through the object m itself: the two splitting arrows are both
represented by m, with their different typed endpoints. The
fixed-point equations and m squared = m prove the two composites.
This is the usual idempotent completion theorem in our actual
algebra; no new general theorem about all monoids is claimed.

## 3. Which idempotents split in the original typed boundary category?

Recall that an arrow A to B in the XXII typed category is an
ordinary nonpassing state whose edges contain both boundary
cliques, and composition is edge union. Every endomorphism
at A is idempotent.

If an endomorphism with edge set H splits through B, then the
two composites of its splitting arrows have identical edge
sets (union in either order). One composite must be H and
the other the identity at B, which has edges B squared.
Therefore H must equal B squared. Conversely when H is such
a clique it contains A squared, hence A is contained in B.
Take arrows A to B and B to A both with edge set H. Their
composites have exactly the required edges and boundaries.
The splitting object is unique, since the diagonal of H
determines B.

    >>> from lattice_filtration_equations.completion_categories_examples import boundary_example
    >>> f,good,bad,u,v = boundary_example()
    >>> boundary_split(good) is not None
    True
    >>> boundary_split(bad) is None
    True
    >>> u.then(v).state==bad.state and v.then(u)==u.target.identity
    True

The bad endomorphism at {a} has edges (a,a),(a,b), not a
complete clique on any subset. Thus the typed boundary
category is not idempotent complete for a frame with at
least two labels. For an empty or
singleton frame all edge sets are cliques and every
endomorphism splits. The example is a genuine categorical
obstruction: a valid idempotent is missing a splitting
object. Completion adds that object without changing
the underlying equation operations.

## 4. Exact cospan interpretation

Let L be the Boolean lattice of all subsets of V squared,
viewed as an ordinary category under inclusion. Its pushout
of X containing Z and Y containing Z is their union, since
a common upper bound is exactly an upper bound of that union.

A cospan from X to Y in L has an apex H containing X and Y.
Its legs are unique; isomorphism of apexes is equality because
L is a poset. Composition of cospans is pushout, hence apex
union. The identity cospan on X has apex X. We use
the standard category of isomorphism classes of cospans
(see [Decorated Cospans](https://arxiv.org/abs/1502.00872)
for the general cospan construction, with trivial decoration
in this case).

Map a boundary object A to its clique A squared, and an
arrow to its edge apex H. This is a fully faithful functor
into Cospan(L), since the boundary objects and the cospan
hom-sets correspond exactly and composition and identities
agree. Its image is the full subcategory on cliques. This
is a cospan category of edge sets, not a claim that the
upstream unrestricted multiplication is the pushout of
vertex-decorated open networks.

The nonpassing full subcategory of the balanced Karoubi
envelope has an even stronger relationship to Cospan(L).
For objects e=(S,T,E,0), f=(U,W,F,0), the full hom criterion
reduces to m=(S,W,H,0) with H containing E and F: the two
rectangles T times S and W times U are already present.
The composite is exactly edge union, since the shared
object's rectangle is contained in both apexes. Map objects
to E and arrows to their H. This functor is fully faithful
and surjective on objects, by the empty-boundary representative.
Its inverse up to natural isomorphism chooses that canonical
representative. Naturality holds because both routes preserve
the same H and their typed endpoints; composition with
the canonical isomorphisms adds no edges. Therefore it
is an equivalence of categories, not an isomorphism
on the unreduced object set.

    >>> from lattice_filtration_equations.completion_categories_examples import cospan_example
    >>> a,b = cospan_example()
    >>> nonpass_cospan(cospan_lift(a))==a
    True
    >>> cospan_lift(a).then(cospan_lift(b))==cospan_lift(a.then(b))
    True

The Karoubi envelope of the typed boundary category is
also equivalent to Cospan(L): its objects are pairs (A,H)
with H containing A squared, and the fixed-point conditions
for an arrow from (A,H) to (B,K) require its edges to contain
H and K. The empty boundary permits every edge set as an
idempotent. The same canonical representatives and
naturality argument give the equivalence. Passing objects
of the larger balanced monoid are not included in this claim.

In Cospan(L), union on objects and on apexes defines a strict
symmetric monoidal tensor with empty edge set as unit.
Interchange is associativity and commutativity of union.
Reversing the cospan is a dagger. Every object is self-dual:
the cup from empty to X union X has apex X and the cap
is its reverse. Both snake composites have apex X and
thus equal its identity. This yields a dagger compact
structure on the completed cospan category. It is not
the original equation multiplication as tensor, and the
clique-only subcategory is generally not closed under
this union tensor (the union of disjoint nonempty
cliques omits cross edges).

    >>> cup = compact_cup(a.frame,a.target)
    >>> i = EdgeCospan.identity(a.frame,a.target)
    >>> cup.tensor(i).then(i.tensor(cup.dagger()))==i
    True

## 5. A universal-property obstruction and exact product theorem

The tensor just constructed is not in general a categorical
product. For Cospan(L), a binary product of objects X,Y
exists if and only if X union Y is the entire edge universe
Omega. When it exists the product is X intersection Y.

Proof of necessity: the number of morphisms from Z to X
equals 2 to the power of the number of edges outside
Z union X. If P is a categorical product, then for every Z
the hom-set to P is in bijection with the product of the
two hom-sets to X and Y. Suppose an edge w is absent from
both X and Y. Compare Z empty with Z={w}. The product
of the two hom counts decreases by a factor of four.
The hom count to P decreases by at most a factor of two.
This contradicts the required bijections. Thus X union Y
must cover Omega.

For sufficiency let P=X intersection Y. The projections have
apexes X and Y. For a cone from Z with apexes U and W, use
the mediator with apex U intersection W. It contains Z
and P. Its composites have apexes

$$
(U\cap W)\cup X=U,\qquad (U\cap W)\cup Y=W,
$$

since X union Y is the whole universe, X is contained in U
and Y in W. If another mediator has apex M, its composites
require M union X=U and M union Y=W. Intersect these
equalities to get M union P=U intersection W. Since a
mediator already contains P, it equals U intersection W.
This proves existence and uniqueness. The full edge set
is both initial and terminal in this category; the empty
edge set is the tensor unit, not the zero object.

    >>> from lattice_filtration_equations.completion_categories_examples import product_example
    >>> p,q,m = product_example()
    >>> m.then(p).target==p.target and m.then(q).target==q.target
    True
    >>> cospan_product(p.frame,p.target,p.target) is None
    True

The analogous coproduct criterion follows by reversing
cospans (dagger). This is a categorical result about the
completed interpretation, in contrast with the products
and coproducts of the thin refinement category of XXII.

## 6. Verification and limits

The independent finite controls compare every singleton
state and every actual binary product with the idempotence
and hom formulas, search all inverse pairs, and check every
idempotent endomorphism splitting. All 512 two-label states
are also checked for idempotent closure. The cospan product
test checks every ordered pair of edge objects of a
two-label frame: for covering pairs it enumerates all
cones and mediators and checks the hom bijection; for
noncovering pairs it excludes every possible product
object by hom counts. These controls are not substitutes
for the general mathematical proofs above.

Lean proves the graph-level idempotence criterion, square
closure, nonpassing hom characterization and pointwise
splitting and product laws. The isomorphism classification,
equivalence and compact structure are established here by
mathematical proofs and finite executable checks; no complete
Lean category instance, universal characterization of the
upstream class Category, or Python correspondence theorem
is claimed. No lattice computation or new dependency is
needed. The next direction is to construct categorical
operations and their certificates directly in the completed
interpretation, with the original expressions as realizations.

## 7. Verified results

[Exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46931723960)
passed for the implementation on Python 3.10 and 3.12 (174 unit
tests and 886 doctests per version), all executable collections,
dependency audits and six Lean modules. PR #41 merged after success.
Both Python jobs reproduced the singleton controls:

| Finite check | Count |
| --- | ---: |
| Contextual states | 16 |
| Idempotents | 14 |
| Karoubi arrows | 471 |
| Isomorphic ordered object pairs | 32 |
| Split idempotent endomorphisms | 54 |

The two-label regression checked all 512 states, including 322
idempotents, and all 256 ordered pairs of the 16 edge objects
for the product criterion. The 81 covering pairs have 4096
cones across their possible test objects, each checked against
its unique mediator. The remaining pairs are excluded by
hom-cardinality comparisons over every candidate product object.
These are finite controls of the general proofs, not evidence of
an unrestricted category interpretation or runtime advantage.
