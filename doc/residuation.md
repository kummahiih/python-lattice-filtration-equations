# XXVI. Categorical residuation: derive unknown factors

This chapter uses the balanced ordinary contextual category K and its
free-zero quantaloid from [XXV](hom-enrichment.md). Write composition
in execution order a*x (first a, then x). For typed a:A -> B and
h:A -> C, seek the greatest x:B -> C with a*x below h. The dual
problem fixes a:B -> C and seeks x:A -> B below h after composition.
The order is contextual state inclusion within the specified hom.
It is not graph equality with different endpoints, typed linear-map
equality, geometric isometry or the original category subtraction.

## 1. Read the inequality as output-bit obligations

Let a=(S,T,E,p) be fixed on the left, h=(U,W,F,q) the bound, and
x=(X,Y,H,r) unknown. Actual multiplication has state

    (S union pX, Y union rT, E union H union T times X, p and r)

Here a Boolean multiplying a set means either the set or the empty
set. Comparing each output component separately proves the following
necessary and sufficient conditions for ordinary states:

* Constants: S contained in U and E contained in F.
* Allowed left bits: X is contained in the set of v with T times {v}
  contained in F, and additionally v in U if p is true.
* Allowed right bits: Y contained in W.
* Allowed edge bits: H contained in F.
* Allowed pass: r may be true iff T is contained in W and either
  p is false or q is true.

There is no coupling between unknown bits in the product inequality.
The fixed term contributes its constant left boundary and edge set;
each optional input bit independently contributes zero or more output
bits. For a fixed right factor a=(S,T,E,p), the dual conditions are:

* Constants: T contained in W and E contained in F.
* X contained in U.
* Y contained in the set of u with {u} times S contained in F, and
  additionally u in W if p is true.
* H contained in F.
* r may be true iff S contained in U and either p is false or q true.

These formulas use the actual product, not division of a numerical
matrix or inversion of a function. They apply to ordinary states with
both identity ports or neither. Literal I/O dispatch remains separate.

## 2. Typed closure: the apparent need for a search disappears

Intersect the raw allowed bits with the XXV hom universe (forced plus
optional bits). In general, a constraint on allowed bits of a
dependency ideal would require deleting triggers whose prerequisites
are forbidden. **For these particular typed residuals that extra
pruning is unnecessary.** If the constants fit, all forced bits fit
and the raw intersection is already an ideal.

Proof for fixed a:A -> B and bound h:A -> C. Write the middle object
B=(J,K,G,t), the target C=(L,M,N,v). The forced bits of x are left J,
right M, and edges G union N. The fixed-point equations for a give
G contained in E, K contained in T, T times J contained in E, and
J contained in S if p holds. Those for h give M contained in W,
N contained in F and W times L contained in F. Together with the
constant inequalities these imply that every forced bit is allowed.

Now check the dependency rules of the unknown hom:

* An allowed left bit x requires each edge (k,x) for k in K.
  Since K is contained in T, these edges are allowed.
* An allowed right bit y requires each edge (y,l) for l in L.
  Since y belongs to W, these edges are allowed by the right
  fixed-point equation for h.
* An allowed pass requires all left L and right K. The pass condition
  gives T contained in W, hence right K is allowed, and T times L
  is contained in F. If p holds then q holds; h's passing condition
  gives L contained in U. Thus every required left bit is allowed.

Forbidden bits of the unknown hom cannot be required by an allowed
trigger, by XXV. This proves closure. The left-factor case is dual
under the edge-and-boundary reversal of XXIV. Consequently a typed
ordinary solution exists **iff the fixed constant output fits**.
It is not necessary to enumerate terms, ideals or candidate states.

Every ordinary feasible factor is below the allowed-bit arrow;
that arrow itself is feasible. If the constants fail, there is no
ordinary feasible factor, not even the ordinary least arrow.
The greatest factor is the distinct formal zero of the result type.
For a formal-zero fixed arrow, the greatest factor is the ordinary
top regardless of the bound. For an ordinary fixed arrow and a
formal-zero bound, the greatest factor is formal zero.

In every case this proves the adjunction
a*x <= h iff x <= R(a,h), and its left-factor dual, including formal
zeros. In particular these are residuals in the usual quantaloid
sense (right adjoints of composition maps; compare I. Stubbe,
[Categorical structures enriched in a quantaloid](https://arxiv.org/abs/math/0409473)).
The general existence of such adjoints is standard; the concrete
allowed-bit and typed closure formulas are the contribution here.

    >>> from lattice_filtration_equations.residuation_examples import obstructions
    >>> impossible,strict,cross,pieces = obstructions()
    >>> impossible.plan.constant_missing=={("left","x")}
    True
    >>> impossible.factor.ordinary is None
    True
    >>> not strict.exact and strict.factor.ordinary is not None
    True

In the first example C(x)*O cannot be followed by an ordinary
factor so as to lie below C(): its constant left boundary x
cannot disappear. The result is formal zero, not C() or O.
In the second, C() followed by any ordinary factor cannot pass
through, so it cannot attain the ordinary target C(I), although
a greatest inequality factor exists. No solution to an inequality
is automatically an equality solution.

## 3. Exact factorization as an output-cover problem

The greatest inequality factor R attains h iff any exact factor
exists. Necessity follows by monotonicity: if a*x=h, then x <= R
and h <= a*R <= h, so equality holds. Sufficiency uses R itself.

For ordinary operands we can describe *all* exact factors without
enumerating them. Start from the constant output and the output
contributions of the forced bits. For each missing bit of h, record
a clause containing every allowed optional input bit which can
produce it. An empty clause proves impossibility. Otherwise, an
ordinary factor is exact iff its optional bits form an ideal inside
the cap and meet every clause. This is a finite monotone cover
problem with explicit implications, not a promise of unique or
efficient minimum-factor discovery. The formal zero cases follow
directly from absorption.

A two-label worked example in the endomorphism hom of C(I):

    a = O*C(a_label)
    h = boundary(right={a_label}) + frozen_edge(a_label,b_label)

The actual target term is constructed with the frame's verified
boundary repair (the boundary and frozen-edge summands above are
descriptions of the state, not new operators). The unknown may have
left b, right a, edge (a,b), and/or pass, and no other bits.
The target right a can be produced either by the unknown right a
or by pass, and its edge (a,b) either by the unknown left b
or by a frozen edge (a,b). Both clauses must be satisfied.
The four inclusion-minimal solutions are the four cross choices;
each clause has three nonempty subsets, so exactly nine of the
sixteen ordinary inequality factors are exact. There is also a
formal-zero inequality solution, which is not exact.

    >>> from lattice_filtration_equations.residuation_examples import cover_example
    >>> from lattice_filtration_equations.hom_enrichment import PASS
    >>> a,h,r,x,y = cover_example()
    >>> r.exact and a.then(x)==h==a.then(y)
    True
    >>> dict(r.plan.clauses)=={("right","a"):frozenset({("right","a"),PASS}),("edge","a","b"):frozenset({("left","b"),("edge","a","b")})}
    True
    >>> x.leq(r.factor) and y.leq(r.factor)
    True
    >>> not x.leq(y) and not y.leq(x)
    True

The first actual factor is C(b)*O + O*C(a), producing the edge
by the cross-port rectangle. The second explicitly supplies the
edge and both I ports, propagating a through the composition.
These are different contextual arrows satisfying the same typed
equation. Both boundaries of the product are checked, not just
the edge set. The residual contains both alternatives and more.
This gives a human-readable explanation of nonuniqueness.

A second two-label regression uses genuinely different middle
and target idempotents. Its allowed optional bits form the XXV
diamond (pass requires both boundary bits, each requires the
edge). The same cap proof works without deleting any additional
bits; reversal independently checks the left-factor answer.

## 4. Principal ideals as a proof calculus for composition

For every ordinary typed arrow m with optional ideal J, write it
as the join of the least arrow and the principal ideals at the
maximal elements of J. Including the ordinary least is essential
when J is empty. The maximal elements are obtained by removing
each prerequisite of another included bit. By XXV's nonempty join
distributivity, the product of two such expressions is the join
of every pair of component products. Keep the two least-arrow
components as well: they are not absorbing zeros. Each component
is an actual category expression and its product is checked.

A singleton example has m=O*C(x), n=C(x)*O in End(C(I)).
Each is a least component plus one principal component. Only the
product of the two principal components contains edge (x,x).
Thus the edge arises from the interaction of two generators;
a procedure retaining only effects against the least component
would miss it.

    >>> cross.state.edges=={("x","x")}
    True
    >>> len(pieces),sum(bool(p.state.edges) for p in pieces)
    (4, 1)

This is a proof decomposition, not an assertion that expanding
principal pairs saves computation or yields optimal expressions.
The least ordinary component is not the formal zero.

## 5. Verification and limitations

Run python -m lattice_filtration_equations.residuation_examples.
The singleton control builds the complete actual upstream product
table independently, determines typed homs by fixed-point
equations, and checks both adjunction directions for every fixed
arrow, bound and compatible candidate, including formal zeros.
The cover clauses are also checked for every feasible ordinary
candidate. The two-label and empty-frame regressions exercise
actual term realizations, mixed object types, alternative exact
factors, reversal, impossible and strict inequalities.

An independent Boolean-state calculation predicts these counts
for the singleton frame (both directions combined):

| Control | Count |
| --- | ---: |
| Residual queries | 71598 |
| Candidate adjunction checks | 319804 |
| Ordinary greatest factors | 48212 |
| Formal zero greatest factors | 23386 |
| Exact factorization queries | 39284 |
| Strict residual queries | 32314 |
| Ordinary constant failures | 10198 |

The control asserts these counts against the actual term table.
The model found no additional forced-bit failure or dependency
pruning among ordinary feasible queries, as proved in section 2.
CI must confirm actual counts. The Lean graph-model additions
formalize the ordinary cap equivalences and a typed maximality/
exactness implication; the entire typed cap-closure and Python
correspondence are not claimed as Lean theorems.

This research stays within the balanced finite frame and fixed
connector, uses no metric information, and makes no runtime or
memory speedup claim. Inverse equations with *both* factors
unknown are not solved by a single residual, and enumerating
minimal exact covers can still be combinatorial. No unrestricted
category-equation solver or global term-cost optimality is claimed.

**Python example source:** [`residuation_examples.py`](../src/lattice_filtration_equations/residuation_examples.py)
