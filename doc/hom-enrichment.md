# XXV. Hom lattices, dependency ideals and two zero constructions

Work in the fixed finite balanced ordinary contextual category K of
XXIII–XXIV. A typed arrow is a pair of fixed endpoints and an ordinary
state; equality requires both. Nothing here identifies graph equality,
typed linear maps or geometric isometry. No Gram data is needed.

## 1. Read the dependencies of an equation

For e=(S,T,E,p), f=(U,W,F,q), the least arrow has state
(S,W,E union F, false). This is an arrow: the two required rectangles
T times S and W times U are already present by object idempotence.
These boundaries and edges are forced true. The flag is forbidden if
either object is nonpassing; left bits outside S are forbidden if p
is false, right bits outside W if q is false. All other bits are optional.

The remaining fixed-point conditions are exactly the unary implications:

* pass implies each left bit in U and right bit in T;
* left(x) implies edge(t,x) for each t in T;
* right(y) implies edge(y,u) for each u in U.

A forced trigger requires only forced consequences by idempotence;
a forbidden consequence has only forbidden triggers by the flag
restrictions. Therefore delete all rules involving forced or forbidden
bits. On the optional bits, order a prerequisite below its trigger and
take reflexive transitive closure. The order is antisymmetric: the
nontrivial rules strictly descend from flag to boundary to edge.
An arrow determines the ideal of optional bits present. Conversely,
adjoining the forced bits to any down-set gives an arrow, by the
complete XXIV criterion. These maps are inverse and order preserving.
Thus union and intersection are closed, and the hom-set is a finite
distributive lattice. Union is the actual addition and intersection is
the actual term a-(a-b), with identical typed endpoints.

This is an explicit instance of Birkhoff representation, not a new
general representation theorem (see the [formal Birkhoff theorem](https://isa-afp.org/entries/Birkhoff_Finite_Distributive_Lattices.html)).
Every nonempty ideal is the union of principal ideals of its maximal
bits; principal ideals are exactly the nonbottom join-irreducibles.
Indeed if a principal ideal is a union, one summand must contain its
generator. Conversely a nonprincipal ideal is the union of strictly
smaller principal ideals. Thus the dependency order is the canonical
join-irreducible poset, with concrete names derived from the equation.

    >>> from lattice_filtration_equations.categorical_foundations import Frame,State
    >>> from lattice_filtration_equations.categorical_completion import KaroubiObject
    >>> from lattice_filtration_equations.hom_enrichment import *
    >>> f = Frame(("x",))
    >>> z = frozenset()
    >>> p = KaroubiObject(f,f.state(f.unit))
    >>> e = KaroubiObject(f,State(z,f.universe,z,True))
    >>> q = KaroubiObject(f,State(f.universe,z,z,True))
    >>> d = dependencies(e,q)
    >>> d.principal(PASS)=={PASS,("left","x"),("right","x"),("edge","x","x")}
    True
    >>> len(tuple(d.ideals()))
    6
    >>> top = d.arrow(d.principal(PASS))
    >>> f.state(top.term)==top.state
    True

In this example requesting passage forces both boundary bits; either
boundary forces the same loop. There are exactly six choices: no bits,
loop alone, loop plus either boundary, loop plus both boundaries,
or all four. This is a deduction about all valid typed expressions,
not a guess from a particular drawing. For arbitrary requests for
positive optional bits, union of their principal ideals is the least
arrow satisfying the requests. A negative observation is compatible
iff it is absent from that closure (and not forced). This yields an
explicit least completion with human-readable prerequisite paths.

    >>> d.least_with([PASS])==top
    True
    >>> d.least_with([PASS],[("edge","x","x")]) is None
    True
    >>> d.ideal(d.least_with([("left","x")]))=={("left","x"),("edge","x","x")}
    True

## 2. Composition distributes over nonempty joins

In the balanced state product, each output bit is a disjunction of
constants and conjunctions with at most one variable bit from each
factor. Holding either factor fixed, Boolean distributivity implies
preservation of binary unions. It follows by induction that each
composition map preserves all nonempty joins (the homs are finite).
Hence K is enriched in finite nonempty-join semilattices, not yet
necessarily in Sup. It does not generally preserve meets.

Take the singleton frame and the endomorphisms of its ordinary
passing unit, the object represented by C(I). Every balanced state
is an endomorphism there. Define a=C(I), b=C(x)*O, z=C(). The actual
intersection a meet b is z. Both a*b and b*b equal b, but z*b=z.
Thus right composition by b does not preserve meets. Dually
c=O*C(x), c*a=c*c=c while c*z=z. A singleton label is minimal:
in the empty frame all products are conjunction on flags and each
hom has one or two elements, so both meets and joins are preserved.

    >>> from lattice_filtration_equations.hom_enrichment_examples import witnesses
    >>> a,b,z,c = witnesses()
    >>> meet(a,b)==z and a.then(b)==b==b.then(b)
    True
    >>> meet(a,b).then(b)==z!=meet(a.then(b),b.then(b))
    True
    >>> c.then(meet(a,c))==z!=meet(c.then(a),c.then(c))
    True

The ordinary least arrow is not absorbing: b*z=b, and z*c=c.
This matters because composition preserving empty joins is precisely
absorption by typed least arrows. C() is not an absorbing zero here,
nor does the literal O acquire that meaning. It is not even an
ordinary term of the balanced frame.

## 3. Freely adjoin a new zero to every hom

Keep objects and all ordinary arrows. Add a new distinct bottom
0(e,f) to each hom. Its composition with every compatible arrow
is the new zero of the result type. For two ordinary arrows keep
the original composition. Associativity and identities follow from
K if all factors are ordinary, otherwise both associations are the
same typed zero. Binary joins among old arrows remain old; joining
with zero returns the other arrow. A finite hom with a new bottom
has arbitrary joins, and composition preserves them by the previous
nonempty law and zero absorption. Thus this is a quantaloid, a
category enriched in complete join semilattices (see the definition
in [Diagonals between Q-distributors](https://www.sciencedirect.com/science/article/abs/pii/S0165011420303997);
also I. Stubbe, Categorical structures enriched in a quantaloid).

Universal property: for any quantaloid Q and functor F:K -> Q
preserving nonempty joins, there is a unique all-join-preserving
extension. Keep F on objects and old arrows; send each new zero to
the appropriate empty join in Q. The functor equations hold by
absorption in Q; the join equations follow by ignoring new zeros
in nonempty old families, or taking the empty join otherwise.
Uniqueness is forced by preservation of empty joins. This is the
usual free bottom extension of nonempty-join homs, not an assertion
that all ordinary graph expressions form a quantaloid.

    >>> x = ZeroArrow.lift(b)
    >>> y = ZeroArrow(z.source,z.target)
    >>> y != ZeroArrow.lift(z)
    True
    >>> x.then(y)==y==y.then(x) and x.join(y)==x
    True

For nonempty V, no smaller completion retaining all original arrows
faithfully and their nonempty joins is possible on these objects.
Suppose a new zero of some type e -> f were an old arrow. Compose
it before and after with old arrows p -> e and f -> p, where p is
the passing unit and both chosen arrows have the full edge universe.
Such arrows exist by XXIV. The result is an old p -> p arrow with
full edges, and must be the new zero there. But that zero must lie
below the old C() arrow, by absorption into joins. Faithfulness of
nonempty joins reflects order, and full edges are not below empty
edges. Contradiction. Thus every hom requires a genuinely new arrow.
In the empty frame all ordinary bottoms are already absorbing, so
K itself is a quantaloid if one requires bottom-preserving functors.
For the stated universal property with only nonempty-join-preserving
functors, freely adding a new bottom still works even there.

## 4. A distinct quotient by the factorization ideal

The nonpassing arrows are a two-sided composition ideal by XXIV,
and every hom contains a nonpassing arrow (its ordinary least).
Define the Rees-type quotient by identifying all nonpassing arrows
of each type with one zero and keeping passing arrows distinct.
Composition of passing arrows is passing; every composite involving
zero is zero. Nonpassing objects have zero identity and all arrows
to or from them are zero. The ordinary categorical universal property
is immediate: every functor to a category with specified absorbing
zeros which sends the ideal to those zeros factors uniquely through
this quotient by the definition of its classes. This is the
standard ideal-collapse construction, not the free adjunction above.

However the quotient is generally NOT a nonempty-join-preserving
functor to any ordered category with the quotient zeros as bottoms.
In the example above, a and a+b are distinct passing arrows but b
maps to zero. Preservation would require their images to be equal.

    >>> ReesArrow.quotient(b)==ReesArrow.quotient(z)
    True
    >>> ReesArrow.quotient(join(a,b))!=ReesArrow.quotient(a)
    True

The enriched quotient forced by both nonempty-join preservation
and killing the ideal is smaller. Each hom between two passing
objects has two values (false/true); every other hom has only false.
Join is disjunction, composition conjunction, and the identity is
the object's flag. This is a quantaloid with the same objects.
The flag functor preserves nonempty joins and sends the ideal to
zero. To see its universal property, the maximal nonpassing arrow
in any hom between passing endpoints has all ordinary boundaries
and edges present. Joining it with ANY passing arrow yields the
same top. Hence every nonempty-join-preserving functor killing the
ideal must send all passing arrows of that type to the same image.
The images of the two flags uniquely determine a quantaloid functor
(the false image is zero); composition, identity and joins follow
from the surjectivity of the flag functor on each hom. This is a
different, lossy construction; even passing boundary and edge
information is collapsed, unlike the free completion.

    >>> FlagArrow.quotient(join(a,b))==FlagArrow.quotient(a)
    True
    >>> FlagArrow.quotient(b)==FlagArrow.quotient(z)
    True

## 5. Verification and limits

Run python -m lattice_filtration_equations.hom_enrichment_examples.
The singleton actual upstream table independently evaluates products,
additions and difference intersections, checks the complete ideal
bijection of every hom, both binary distributive laws for every
composable hom triple and counts meet failures. Tests also compare
selected two-label and empty-frame homs against independent fixed-point
enumeration, and exercise the typed zero and Rees operations. These
are finite controls, not proofs of Python correspondence at arbitrary
size or measurements of runtime improvement. The general derivations
above are mathematical proofs; Lean extends the graph-model typed
laws, not the entire universal-property argument or Birkhoff theorem.
No geometry, dependency changes or upstream changes are needed.
An independent 4-bit Boolean state model executed during the session
predicts 196 homs, 471 arrows, 1911 parallel ordered pairs, 191282
binary distribution checks and 7808 meet failures (both sides
combined). There were 2440 bottom-absorption failures on each side.
These are model counts, not actual upstream or Lean CI results. The
regression asserts the first five counts against the actual term table.
CI status and actual counts must be recorded after the exact head runs.

**Python example source:** [`hom_enrichment_examples.py`](../src/lattice_filtration_equations/hom_enrichment_examples.py)
