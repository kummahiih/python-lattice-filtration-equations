# XXII. Categorical foundations of the actual category algebra

The previous increments developed geometric premises for deriving
category equations. Here the user-directed priority is to establish
which mathematical categories the original operations actually define.
We keep the same connector and upstream dependency, and distinguish
term multiplication, categorical composition, and the geometric map.
Nothing in this chapter assumes that the upstream class name Category
makes its unrestricted multiplication a category operation.

## 1. An obstruction in the actual algebra

Take distinct ordinary labels x,y. In the following counterexample
all three factors are ordinary terms; the middle factor has an I
sink but no I source. Its asymmetric pass-through is essential.

    >>> from lattice_filtration_equations.categorical_foundations import *
    >>> f = Frame(tuple("xy"))
    >>> left,right = associativity_obstruction(f,"x","y")
    >>> from lattice_filtration_equations.graph_completion import _edges
    >>> _edges(left) == frozenset()
    True
    >>> _edges(right) == frozenset({("x","y")})
    True
    >>> context_equal(left,right)
    False

In symbols the factors are C(x), C(I)*O, C(y). The first grouping
cannot connect x to y; the second grouping propagates y through
the asymmetric middle sink and creates that connection. Consequently
even graph equality does not give associativity on all terms.
Literal I also differs contextually from the ordinary graph-equivalent
C(I): a binary operation always returns an ordinary mediate term.

    >>> f.I == f.unit, context_equal(f.I,f.unit)
    (True, False)

We do not change this behavior, assume a quotient that identifies
these different contextual states, or claim a category on all
unrestricted expressions.

## 2. A strict monoidal category of refinements

Fix a finite ordinary label universe V and one connector. Exclude
literal I/O as whole terms, category-valued atoms other than the
same connector's literal I at exposed ports, and any frozen edges
outside V squared. Restrict ordinary states so that the two exposed
I flags agree. Write a state as (S,T,E,p), with S,T subsets of V,
E a subset of V squared, and p a shared Boolean pass-through flag.
The actual exposed sets contain I in both precisely when p is true.
Here S means upstream sinks (left boundary), T sources (right
boundary). Both may be independent of the frozen edges.

Every such state is realized by a genuine ordinary category expression:
union its edge stars and repair both boundaries using the existing
C,O,+,- constructions. All representatives with this state are
contextually equal on the supported grammar and fixed connector.
We take these contextual classes as objects, not raw expression trees.

For a=(S,T,E,p), b=(U,W,F,q), direct inspection of the original
ordinary multiplication gives

$$
a*b=(S\cup pU,\ W\cup qT,\ E\cup F\cup(T\times U),\ pq).
$$

Here pU is U if p is true and empty otherwise. Multiplication and
addition preserve the shared pass-through property; subtraction
does too, since the two equal flags are discarded in the same way.
The ordinary unit is C(I), represented by empty S,T,E and true p.
This is not a claim that literal I equals C(I) contextually.

For a third state c=(X,Y,H,r), the frozen edges in either grouping
are exactly

$$
E\cup F\cup H\cup(T\times U)\cup(W\times X)
\cup q(T\times X).
$$

The left boundary in either grouping is $S\cup pU\cup pqX$,
the right boundary is $Y\cup rW\cup rqT$, and the flag is pqr.
This proves associativity for arbitrary finite frames, not only
the executable sample. Substituting the ordinary unit proves
both unit laws. In fact the ordinary multiplication formula
only needs the middle term's two I flags to agree for associativity.
We restrict all objects to balanced states for closure.

Define the refinement order by componentwise inclusion of S,T,E
and the Boolean order false below true. This is a partial order;
the formula for multiplication is monotone in both inputs.
A partial order gives a thin category: exactly one arrow a to b
when a is below b, identity is reflexivity, composition transitivity.
Multiplication defines a bifunctor on these arrows by monotonicity.
The unit and associativity equalities prove that this is a strict
monoidal category, in general not symmetric. The categorical
identity of an object is its reflexive inclusion, not the term I.
The tensor unit is the ordinary C(I) object.

    >>> a,b = f.C("x"),f.C("y")
    >>> same_class(f,f.tensor(a,f.unit),a)
    True
    >>> same_class(f,f.tensor(a,b),f.tensor(b,a))
    False
    >>> i = f.inclusion(a,a+b)
    >>> i.tensor(f.inclusion(b,b)).source == f.state(a*b)
    True

The state order is isomorphic to a Boolean lattice of two copies
of V, V squared, and one shared flag. Binary join is actual +.
Binary meet is actual a-(a-b), the componentwise intersection.
Their universal properties are the usual order equivalences:
a+b is below c exactly when both a,b are below c; c is below
the meet exactly when it is below both. Thus + is a coproduct,
and meet a categorical product, in this thin category. Pushouts
of existing spans are joins, pullbacks of cospans are meets.
The initial object is C(), not the tensor unit. Both operations
distribute over binary join in the sense that tensor preserves
binary joins separately (not empty joins: C() is not annihilating).
This is an ordered monoid, not a unital quantale with the stated
join, nor a symmetric monoidal category.

    >>> same_class(f,f.meet(a,a+b),a)
    True
    >>> same_class(f,f.tensor(f.bottom,a),f.bottom)
    False
    >>> from lattice_filtration_equations.categorical_examples import exhaustive
    >>> exhaustive()
    (16, 256, 4096, 1296)

All 16 singleton-frame states, 256 actual upstream binary products
and 4096 state triples are checked, including the universal properties,
both binary distributivities and 1296 comparable-pair triples on
both sides. The theorem above is not inferred solely from this count.

## 3. A typed category with the original multiplication as composition

The refinement category has terms as objects, not as arrows. For a
different, genuinely typed interpretation, let objects be subsets
A of V and take ordinary nonpassing terms with left boundary A and
right boundary B as candidate arrows A to B. Raw boundary matching
alone is insufficient: composing two such terms inserts the complete
directed clique on the shared boundary (including loops).

In fact no boundary-matched identity on a nonempty A can act
as an identity on all unsaturated terms at A, since multiplication
must add the edges A squared. This follows directly from the actual
product formula even if one chooses a different candidate identity.
For example C(x)*C(y) has no loop at x, but composition with any
ordinary nonpassing candidate x-to-x identity adds that loop.

Instead define a typed arrow A to B to have edge set E satisfying

$$
A^2\cup B^2\subseteq E.
$$

The identity at A is the ordinary idempotent term

    e_A = C(A)*C(A)

where C(A) means applying C to all labels of A. This supplies
exactly the clique A squared. For composable arrows E:A to B and
F:B to D, multiplication has boundaries A,D and edge set
$E\cup F\cup B^2=E\cup F$. The composite retains both endpoint
cliques, and composition is associative. The two identity laws
follow because the arrow already contains both endpoint cliques.
This defines a category with distinct parallel arrows, not just
a preorder. Each hom-set is ordered by edge inclusion, and
composition is monotone in both arrows.

    >>> from lattice_filtration_equations.categorical_examples import typed_example
    >>> g,ab,bc,cd = typed_example()
    >>> ab.then(bc).then(cd)==ab.then(bc.then(cd))
    True
    >>> g.boundary_identity(("a",)).then(ab)==ab
    True
    >>> ab.then(g.boundary_identity(("b",)))==ab
    True

This construction is precisely the full subcategory of the
Karoubi envelope of the one-object category of the balanced
monoid on the idempotents e_A. With left-to-right composition,
a Karoubi arrow m from e_A to e_B satisfies e_A*m=m=m*e_B.
If these equalities hold, the left and right boundaries must
be A and B, the shared flag must be false, and both endpoint
cliques must already be contained in E. Conversely those
conditions imply the two equalities by the product formula.
This identifies the hom-sets, identities and composition,
rather than merely suggesting an analogy to category theory.
The executable regression checks the iff on every singleton
state and every pair of its boundary subsets. We do not claim
that this is the whole idempotent completion.

The identity here is not the graph of an identity relation in Rel:
it is a complete clique, and composition retains the internal
edges, not relational composition. Nor is the original operation
identified with decorated-cospan composition by pushout.

## 4. A precise geometric functor and a nonfunctoriality result

The Gram embedding of previous increments is not automatically
a functor on the refinement order. On the fixed positive-size
frame V use its declared ordering for both rows and columns,
retain isolated labels, and take a fixed positive regularizer r.
If A is the frozen-edge adjacency, define G=AA^T+rI as before.
Let the group of permutations of V act on the states by
relabeling both exposed boundaries and frozen edges while
preserving the shared flag. The action groupoid has states as
objects and permutations carrying one to another as arrows.
Composition is function composition; distinct permutations may
have identical source and target but are still distinct arrows.

A permutation matrix P sends the adjacency to PAP^T and hence

$$
G'=P G P^T,\qquad P^T G' P=G.
$$

Map a state to its positive-definite coefficient lattice and a
relabeling to P as an integral coefficient-column map. P is
unimodular and isometric. Identity and composition are preserved
by the permutation matrix representation; hence this is a
covariant functor to the category of positive-rank Euclidean
lattices with integral isometric isomorphisms. The row ordering
and regularizer are fixed throughout each functor. It forgets
boundary information on objects and is not full: for example
minus identity is an isometry but not a permutation matrix.
This is an exact typed functor, not a claim of monoidal
preservation or an interpretation of raw * as matrix product.

    >>> from lattice_filtration_equations.categorical_examples import geometric_example
    >>> p,q,r = geometric_example()
    >>> r.lattice_map()==p.lattice_map().then(q.lattice_map())
    True
    >>> r.lattice_map().is_isometric_isomorphism
    True

By contrast take old edges {(a,a)} and add (b,a), keeping both
boundaries unchanged and regularizer one. The state increases
in the refinement order, while the difference of the new and
old Grams is

$$
\begin{pmatrix}0&1\cr 1&1\end{pmatrix}.
$$

At coefficient vector (1,-1) its quadratic form is -1. Thus
the Gram assignment is not order preserving for the Loewner
positive-semidefinite order. The identity coefficient matrix
is not an isometry between these two objects either.

    >>> from lattice_filtration_equations.categorical_examples import nonmonotone_gram
    >>> nonmonotone_gram()[2] == -1
    True

This refutes those proposed categorical interpretations on
arbitrary refinements; it does not refute all possible functors
to other metric categories.

## 5. Relating the deductions to the new categories

A verified masked completion on this fragment preserves both
boundaries and only adds frozen edges. The older XIX fixture has
an intentionally asymmetric I sink, so it is outside this fragment.
For this categorical example we add its missing I source (using
O*C(I)) without changing any frozen edge or observation bit, then
run the same Gram deduction on the balanced term. Therefore it is a
refinement morphism, not an equality rewrite. The geometric
certificate provides a sufficient mathematical premise for
the extension, while the categorical order records its type.
Composition of such inclusions is transitive, and the tensor
of two inclusions is well-defined by the monotonicity theorem.
This alone does not say that the geometric constraints are
preserved by every tensor context or that an arbitrary
refinement is a certified deduction.

    >>> from lattice_filtration_equations.categorical_examples import completion_example
    >>> a = completion_example()
    >>> a.target.edges-a.source.edges == {("e","y")}
    True
    >>> a.source.sinks==a.target.sinks and a.source.sources==a.target.sources
    True

The earlier expression equality checks remain separate:
equivalence of two contextual states is identity in the thin
category; a completion is generally a strict arrow, and a
lattice isometry need not preserve category graph state.

## 6. Related mathematics and proof scope

The standard ordered-monoid-to-monoidal-category construction is
described in Fong and Spivak, [Seven Sketches in Compositionality](https://arxiv.org/abs/1803.05316),
chapter 2 (our monoidal order is not assumed symmetric).
The idempotent construction is the standard
[Karoubi envelope](https://ncatlab.org/nlab/show/Karoubi%20envelope).
The results here identify concrete objects, laws, obstructions
and idempotents for the actual upstream operator semantics.
Mokhov's [Algebraic Graphs with Class](https://doi.org/10.1145/3122955.3122956)
also uses overlay and a connection operation, but its connection
uses all vertices and its empty graph is a connection unit;
here boundaries and an ordinary I flag are essential, and
chains need not have transitive edges. Fong's
[Decorated Cospans](https://arxiv.org/abs/1502.00872) composes
via pushouts and is not identified with our complete cross-port
connection. These are comparison points, not a comprehensive
novelty review.

Lean proves the key ordinary graph-model associativity, unit,
monotonicity, universal meet/join, clique identities and their
necessity, matched edge union and the actual associativity
counterexample. The categorical constructions and the Gram
functor follow mathematically as above; their complete Lean
category instances, full Python correspondence, and equivalence
to any standard category of open networks are not claimed.
Run python -m lattice_filtration_equations.categorical_examples
for finite controls and actual category expressions.

**Python example source:** [`categorical_examples.py`](../src/lattice_filtration_equations/categorical_examples.py)
