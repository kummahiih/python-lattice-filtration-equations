# XXIV. Passing morphisms, factorization ideals and adjunctions

This chapter continues the full Karoubi category K of XXIII, with
the same balanced contextual state model, fixed finite ordinary
label universe V, connector and actual category-equation operations.
The nonpassing full subcategory N is equivalent to the edge cospan
category described there. No Gram data is needed.

## 1. Complete hom-set description

For idempotents e=(S,T,E,p), f=(U,W,F,q), choose an arrow flag r.
It must satisfy r at most p and q. Choose its left boundary X
containing S (and U if r is true); X is exactly S if p is false.
Choose its right boundary Y containing W (and T if r is true);
Y is exactly W if q is false. Its minimal required edge set is

$$
H_0=E\cup F\cup(T\times X)\cup(Y\times U).
$$

Any superset H of this set in the fixed universe of edges Omega
is allowed, independently of other choices. This is the XXIII
fixed-point criterion solved for the hom parameters: there is no
other constraint. The exact hom cardinality is

$$
\sum_{r,X,Y}2^{|\Omega|-|H_0|},
$$

where the sum uses exactly the above admissible choices. In
particular, the passing part has both passing and nonpassing
arrows between passing objects. The all-passing arrows alone form
a subcategory on the passing idempotents. Composition uses the
original multiplication, with boundaries and the flag given by
XXII and edge union plus the cross-port rectangle. No new
abstract multiplication is substituted.

    >>> from lattice_filtration_equations.passing_categories import *
    >>> from lattice_filtration_equations.categorical_foundations import Frame,State
    >>> f = Frame(("x",))
    >>> z = frozenset()
    >>> p = KaroubiObject(f,f.state(f.unit))
    >>> n = KaroubiObject(f,State(z,z,z))
    >>> hom_count(p,n), hom_count(n,p), hom_count(n,n)
    (4, 4, 2)

The unit has no ordinary ports and the target has no ordinary
ports, so both X choices allow either edge set. The exact count
is four in each mixed direction.

## 2. A two-sided morphism ideal

The flag of a composite is the conjunction of the flags. Thus
nonpassing arrows are closed under composition on either side
by arbitrary compatible arrows. They form a two-sided ideal of
morphisms in K (not a claim about a ring ideal).

More precisely, an arrow m=(X,Y,H,0) from e to f factors through
the nonpassing idempotent n_H with empty boundaries and edges H:

$$
e\longrightarrow n_H\longrightarrow f.
$$

Use the two states (X,empty,H,0) and (empty,Y,H,0). Each meets
the respective fixed-point criterion, by the original criterion
for m. Their product equals m, since the middle rectangle is
empty. Conversely any factorization through a nonpassing object
must have nonpassing flag. Hence the ideal consists exactly of
arrows factoring through N. This is a concrete categorical
factorization realized by actual category expressions.

    >>> from lattice_filtration_equations.passing_categories_examples import adjunction_example
    >>> m,h,d,k = adjunction_example()
    >>> a,b = nonpassing_factorization(m)
    >>> a.then(b)==m and not a.target.state.passes
    True

The ideal does not make the entire category an edge-cospan
category. Let n be the empty-boundary, empty-edge nonpassing
object and p the passing unit, in a singleton frame. Take arrows
n to p with right boundary {x}, and p to n with left boundary
{x}, each having empty edge set. Their composite n to n has
the loop (x,x) because the passing middle object allows the
two ordinary boundaries to vary independently.

    >>> from lattice_filtration_equations.passing_categories_examples import obstructions
    >>> f,e,g,left,right,m,k,h = obstructions()
    >>> not m.state.edges and not k.state.edges
    True
    >>> h.state.edges=={("x","x")}
    True

Consequently the object-to-edge-set and arrow-to-apex assignment
cannot extend the nonpassing cospan functor to the full category
by simply forgetting all boundary information: the two empty
apexes would compose to the empty apex, not the loop.

## 3. Exact reflection and coreflection criteria

A reflection of e into N means a universal arrow e to an object
of N: composing with it gives a natural bijection from the hom-set
out of that nonpassing object to each nonpassing target, onto
the hom-set out of e to that target. The dual definition gives
a coreflection. We prove both existence and nonexistence.

**Theorem.** A passing idempotent e=(S,T,E,1) has a reflection
into N if and only if S=V. It has a coreflection into N if and
only if T=V. Every nonpassing object has both.

Necessity for reflection: the nonpassing object n_Omega with
empty boundaries and the full edge universe is terminal in N.
For any nonpassing a, there is exactly one arrow a to n_Omega.
But e to n_Omega has one arrow for every X containing S,
with flag false, empty right boundary and full edges. Thus

$$
|\mathrm{Hom}_K(e,n_\Omega)|=2^{|V\setminus S|}.
$$

If S is proper, no hom bijection with a nonpassing object can
exist. Dually the hom-set from n_Omega to e has size
$2^{|V\setminus T|}$, whereas n_Omega is initial in N.
This gives the coreflection obstruction.

    >>> top = KaroubiObject(f,State(z,z,rectangle(f.universe,f.universe)))
    >>> p = KaroubiObject(f,f.state(f.unit))
    >>> hom_count(p,top), hom_count(top,p)
    (2, 2)
    >>> reflectable(p), coreflectable(p)
    (False, False)

Sufficiency: when S=V (or e is nonpassing), choose the canonical
nonpassing object n_E and the unit eta_e=(S,empty,E,0).
For any nonpassing target b=(U,W,F,0), every arrow e to b has
left boundary exactly S, right boundary W and edges H containing
E and F. The rectangles required by the fixed-point criterion
are already contained by idempotence of e and b. Conversely
every such H defines an arrow. The unique factor through eta_e
has state (empty,W,H,0), which is precisely an arrow n_E to b.
Composition with eta_e recovers H without adding a rectangle.
This is the required bijection, not merely an object assignment.
For coreflection the counit from n_E to e is (empty,T,E,0) and
the dual unique factor has the analogous form.

The bijections are natural in the nonpassing endpoint because
composition there is edge union. For the other endpoint restrict
to the full subcategory of reflectable objects, respectively
coreflectable objects. Define R on objects by n_E and on arrows
by (empty,empty,H,0); the latter is forced by the unit's naturality
square. At a nonpassing middle object the joining rectangle is
contained in the object edge set. At a passing middle object
with full left boundary it is contained in the first arrow's
edge set: the right fixed-point equation requires its right
boundary times the full left boundary to be present. Hence R
preserves composition. It preserves identities as well. The
dual argument uses the full right boundary for coreflection.
The units and counits are natural by the same edge-union
calculation. This proves actual adjunctions on the two maximal
full subcategories of objects admitting the corresponding
universal arrow. On the full K the inclusion N is neither
reflective nor coreflective when V is nonempty, since the
passing unit has both ordinary boundaries empty. For the
empty frame both adjunctions exist everywhere.

    >>> m,h,d,k = adjunction_example()
    >>> reflection_unit(m.source).then(h)==m
    True
    >>> k.then(coreflection_counit(d.target))==d
    True
    >>> reflect_arrow(m)==h and coreflect_arrow(d)==k
    True

## 4. A contravariant involution, not the cospan dagger

Swap the two boundaries and reverse every frozen edge, preserving
the flag. This sends a product to the reversed-order product of
the reversals: the new cross-port rectangle is the reversed
old rectangle. It preserves idempotents and interchanges left
and right fixed-point equations. It therefore defines a
contravariant involutive functor on K, taking reflections to
coreflections (and their unit to the corresponding counit).
This differs from the edge-cospan dagger of XXIII, which swaps
endpoints while retaining its edge apex and does not reverse
the directed edges.

    >>> reverse_arrow(reverse_arrow(m))==m
    True
    >>> reverse_arrow(h)==k
    True

## 5. Two obstructions to lifting the original tensor

The balanced refinement category of XXII has the original
multiplication as its monoidal tensor. This does not imply
a tensor on the one-object category or its Karoubi envelope
using the same operation. In particular idempotents need
not be closed under multiplication.

In a singleton frame take

    e = C(x)*O
    f = O*C(x)

Both are ordinary nonpassing idempotents: their cross-port
rectangles are empty. Their product has both boundaries {x}
but no frozen edges. Its square adds the loop (x,x).
Thus their product is not an idempotent object of K.

    >>> from lattice_filtration_equations.categorical_completion import idempotent
    >>> f,e,g,left,right,m,k,h = obstructions()
    >>> product_idempotent(e,g)
    False
    >>> idempotent(f.state(f.tensor(f.term(e.state),f.term(g.state))))
    False

The general criterion is explicit. For e=(S,T,E,p) and
f=(U,W,F,q), their product is idempotent if and only if

$$
(W\cup qT)\times(S\cup pU)
\subseteq E\cup F\cup(T\times U).
$$

In particular there is no general monoidal product on these
objects given by the raw multiplication. The independently
established union tensor on edge cospans is unaffected.

Nor is the least-idempotent square closure j(a)=a squared
a monoidal nucleus on the ordered monoid. A nucleus would
require j(a)*j(b) below j(a*b) in the refinement order.
Take a=C(x), b=C(). The first product retains the loop from
a squared; the second has no loop, because a*b has empty
right boundary and no edges. The inclusion fails.

    >>> f.state(left).edges=={("x","x")}
    True
    >>> not f.state(right).edges and not f.state(left).leq(f.state(right))
    True

These obstructions do not preclude some different tensor or
a different completion. They rule out two specific natural
proposals using the original operations.

## 6. Verification and scope

The singleton-frame exhaustive control constructs the actual
upstream table on all 16 balanced states. It compares all
hom-sets with the solved boundary-and-edge description and
its counting formula, verifies every nonpassing factorization,
checks every composable pair and the reversal law, verifies
the universal hom bijections for all eligible objects and
nonpassing targets, and checks naturality squares and preservation
of composition for the two adjoints. It also checks the
idempotent-product criterion for every ordered idempotent pair.
The two-label example checks actual unit/counit factorization
and the hom formula against all 512 state candidates in several
hom-sets; an empty-frame control verifies the degenerate case.

Lean now defines typed KObj and KHom structures with their
fixed-point conditions, identity and composition, and proves
the category identity and associativity laws directly from
the graph model of the original operation. It proves ideal
closure via the shared flag and the edge-union laws at full
boundary middle objects. The hom cardinality, universal
bijections, ideal factorization and counterexamples are
proved mathematically here and tested independently in
Python. They are not yet all Lean theorems, and there is no
full Python correspondence or Mathlib category instance.
No geometric or numerical evidence is needed for these
categorical results. Run python -m
lattice_filtration_equations.passing_categories_examples
for the controls and actual category terms.

## 7. Measured verification

Both Python versions reproduced these exact finite control counts:

| Control | Count |
| --- | ---: |
| Balanced singleton states | 16 |
| Idempotents | 14 |
| Karoubi morphisms | 471 |
| Passing morphisms | 98 |
| Nonpassing factorizations | 373 |
| Reflectable objects | 10 |
| Coreflectable objects | 10 |
| Reflection hom bijections | 70 |
| Coreflection hom bijections | 70 |
| Composable pairs | 19287 |
| Reflection composition checks | 2432 |
| Coreflection composition checks | 2432 |

The two-label and empty-frame controls also passed. All
179 unit tests and 917 documentation doctests per Python
version, all runnable examples and dependency audits passed.
The initial Lean build failed on an unqualified reserved
keyword in three simp expressions; qualifying KHom.then
fixed the build, without changing the statement or proof
obligations. All six Lean modules passed on the revised
[exact-head CI](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/46932675264)
before PR #43 merged. No upstream or dependency changes.

The next natural categorical question concerns the hom-set
orders: whether they are distributive lattices with an
explicit poset of dependencies, which joins and meets
composition preserves, and whether a formal zero-adjoining
construction produces a quantaloid. This is separate from
the quotient by the already established factorization ideal.

**Python example source:** [`passing_categories_examples.py`](../src/lattice_filtration_equations/passing_categories_examples.py)
