# XXIX. Square closure, cross terms and safe substitution

Work in one endomorphism hom of the balanced Karoubi category of
XXIII–XXVIII, with the separate formal zero adjoined. All ordinary
products and joins use original category multiplication and addition.
The closure j(x)=x*x is not an equality rewrite on the underlying
graph. We seek a quotient in which replacement by j(x) is justified.

## 1. Discover the cross terms in actual category expressions

For ordinary x=(S,T,E,p) write R(x)=T times S. Squaring fixes S,T,p
and adds R(x). Thus j(x+y) differs from j(x)+j(y) by exactly

    ((T_x times S_y) union (T_y times S_x))
        minus (E_x union E_y union R(x) union R(y)).

This is the complete missing-edge certificate: no interface repair
is needed because the boundaries of the two expressions already
agree. Adding the missing edges as frozen terms with empty boundaries
(using O*C(u)*C(v)*O) repairs exactly the defect. Formal-zero operands
have zero defect. After closing again, j(j(x)+j(y))=j(x+y), even
when raw join preservation fails.

    >>> from lattice_filtration_equations.square_closure_examples import examples
    >>> from lattice_filtration_equations.square_closure import (
    ...     square, cross_join_defect, nucleus_defect, admissible,
    ...     exclusion_witness, quotient_join, quotient_product)
    >>> a,b,x,z,y = examples()
    >>> a.join(b)==x and square(a)==a and square(b)==b
    True
    >>> cross_join_defect(a,b)=={("x","x")}
    True
    >>> quotient_join(a,b)==square(x)
    True

The terms here start as a=C(x)*O, b=O*C(x); their sum is C(x),
whose square C(x)*C(x) introduces a loop. The raw closed join
omits the loop. The full repaired term is (a+b)+O*C(x)*C(x)*O,
with the same exposed boundaries as C(x)*C(x). The independently
computed framed incidence Grams of a and b are identical.
The Gram cannot see the exposed ports that generate the loop.

    >>> f = x.source.frame
    >>> C,O = f.C,f.O
    >>> f.state(a.ordinary.term+b.ordinary.term+O*C("x")*C("x")*O)==square(x).ordinary.state
    True
    >>> tuple(int(f.lattice(t.ordinary.state).det_squared) for t in (x,square(x)))
    (1, 2)

The last result is an exact metric obstruction: rank-one lattices
with squared covolumes 1 and 2 cannot be integrally isometric.
Square-root equivalence is therefore neither contextual graph
equality nor geometric isometry. Typed linear-map equality is a
different notion again; no map equality is inferred from this quotient.

## 2. A complete multiplicative defect

Write S_ab = S_a union (S_b if p_a), T_ab = T_b union
(T_a if p_b). Let D be the edge set of j(a*b), namely

    E_a union E_b union (T_a times S_b) union (T_ab times S_ab).

The difference j(a)*j(b) minus j(a*b) at the edge level is exactly
(R(a) union R(b)) minus D. Both products have the same boundaries
and flag. Consequently the following conditions are equivalent:

* j(a)*j(b) <= j(a*b);
* the multiplicative defect is empty;
* j(j(a)*j(b)) = j(a*b).

The last equivalence uses monotonicity and extensivity of j and
idempotence of j(a*b). Raw equality j(a)*j(b)=j(a*b) requires
also that the reverse edge difference vanish. It can fail even
on the nucleus domain (e.g. passing one-sided boundaries in reverse
order). If either factor is formal zero both sides are formal zero.

    >>> nucleus_defect(x,z)=={("x","x")}
    True
    >>> square(x.then(z))==square(square(x).then(z))
    False

Here z=C(), not the formal zero. The same square-root class x,j(x)
becomes two different classes after multiplying by z. In particular
the unrestricted root partition is not a monoid congruence.

## 3. Largest nucleus domain containing passing endomorphisms

Fix a passing Karoubi object e=(J,K,G,1). Let V be the frame.
Define D_e to contain formal zero, every passing endomorphism,
and exactly the nonpassing ordinary arrows satisfying

    (V minus T) times (V minus S) contained in E.

Call this the complement rectangle condition. It is not the square
idempotence condition R(x) contained in E. In particular there
are non-idempotent members of D_e. For a nonpassing object define
D_e to be the entire lifted endomorphism hom; fixed boundaries
J,K and the forced object edges make every arrow idempotent.

**Sufficiency.** For two passing operands both original rectangles
are contained in the product square rectangle. If a passes and b
does not, R(b) is contained in the product square rectangle.
For a point (u,v) of R(a), if u lies in T_b it is also contained
there; if v lies in S_b the cross product T_a times S_b contains
it. Otherwise b supplies the point by the complement condition.
The case with a nonpassing and b passing is dual. With both
nonpassing, R(a) is covered by the cross product if v lies in
S_b, by the square rectangle if u lies in T_b, and otherwise by
E_b. Similarly R(b) is covered if u lies in T_a or v lies in
S_a, and otherwise by E_a. Thus every pair in D_e has empty
multiplicative defect.

**Closure.** A nonpassing join has two nonpassing inputs; the
complement rectangle of the join is contained in each input
complement rectangle. For a nonpassing product with one passing
factor the surviving boundary of the nonpassing input stays fixed
and the other only grows; the complement rectangle shrinks.
With both factors nonpassing the product boundaries are S_a,T_b.
For u outside T_b and v outside S_a, if u is outside T_a then
E_a contains (u,v); if v is outside S_b then E_b contains it;
otherwise the new cross rectangle contains it. Formal zero is
absorbing for products and neutral for joins. The typed unit
belongs to the domain. Finite arbitrary joins therefore stay
inside it. Squaring also stays inside, since D_e is product closed.

**Necessity / maximality.** Suppose a nonpassing typed a fails
the condition, with missing edge (u,v) outside T_a times V and
V times S_a. Since the object boundaries are forced,
u is outside K and v outside J; (u,v) is not in G.
Choose the passing typed arrow b with
S_b=J union {v}, T_b=K union {u}, and
E_b=G union (K times S_b) union (T_b times J).
The hom characterization proves this is typed and the chosen
edge is not in E_b. The edge is in R(b) but not the product
square of a*b: it is neither an existing edge, a cross edge,
nor in T_ab times S_ab since v is outside S_a. The dual
argument shows the same failure for b*a. This is a constructive
exclusion certificate for each arrow outside D_e.

    >>> admissible(x),admissible(z),admissible(y)
    (True, False, True)
    >>> exclusion_witness(z)[1]
    ('x', 'x')

It follows that D_e is the unique greatest subquantale containing
all passing endomorphisms on which j is a nucleus, and is maximal
among all such subquantales by inclusion. This does not classify
other maximal domains that omit some passing arrows, nor define
a closure of arbitrary non-endomorphisms in the full category.

## 4. Canonical root quotient on D_e

On the domain D_e define x~y iff j(x)=j(y). Closure is monotone,
extensive and idempotent, and the two identities proved above
show that ~ is a congruence for both join and multiplication.
Its quotient is represented by closed elements, with operations

    closed join(a,b) = j(a+b)
    closed product(a,b) = j(a*b).

For example j(j(a)*j(b))=j(a*b) implies associativity of the
closed product by replacing each closed intermediate by its
unclosed product and using original associativity. The same
argument proves distributivity and unit laws by lifting them
from the ordinary domain. Formal zero remains separate.
The quotient map is surjective, and two elements have the same
image exactly when they are roots of the same idempotent.
Membership in D_e is constant throughout each root interval:
the complement rectangle is disjoint from R(x), so the edges
that can vary in a root fiber cannot change admissibility.
This is a canonical quotient of a specified endomorphism
quantale, not a new equality rule for the original library.

    >>> quotient_product(square(x),square(y))==square(x.then(y))
    True

## 5. Verification and limits

Run python -m lattice_filtration_equations.square_closure_examples.
The independent singleton Boolean-state model predicts 70 lifted
arrows in endomorphism homs, 69 in D_e, 1 excluded, 570 ordered
pairs, 4 nucleus failures, 8 raw join failures, 8 raw product
failures, and 537 domain pairs. The regression recomputes these
using actual terms and checks the defect, its absence criterion,
closure of D_e, and the quotient operations. Additional controls
cover a nontrivial two-label passing object, a singleton metric
obstruction, literal boundary termination and the empty frame.
The proofs are finite set arguments; Lean proves pointwise
graph laws, not a full quantale instance or Python correspondence.
No optimization or geometric classification claim is made.
Variable-target exact systems and other maximal nucleus domains
remain open.

**Python example source:** [`square_closure_examples.py`](../src/lattice_filtration_equations/square_closure_examples.py)
