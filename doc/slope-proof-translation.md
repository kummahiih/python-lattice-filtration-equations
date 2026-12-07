# XXX. Translating the canonical-filtration proof

## Scope and source map

Independent reconstruction of the argument around Theorem 10.1 in
Anthropic, *Galactic quasi-polynomial quantum algorithms for integral
and module lattices* (November 2026), Section 10, especially Lemma 10.6,
Theorem 10.7, Corollary 10.8 and the degree inequality of Lemma 10.10.
[Paper and original Lean project](https://github.com/anthropics/formal-math/tree/main/lattices).
This is a theorem-level reconstruction, not a transcription of the
283-page paper or a cryptographic algorithm. The source mapping was
subsequently checked against the PDF and relevant upstream Lean bodies in
[XXXI](slope-source-audit.md); see its audit table for the departures from
the printed proof. In particular, Lemma 10.10(a) is an input to some
alternative arguments below, not to the printed proof of Theorem 10.7.

Goal: can an entire proof be reorganized around calculable
relationships, rather than merely draw its diagrams? We distinguish
original C,I,O,+,*,- graph equations, order/score arithmetic, typed
linear maps, and metric facts. The last three are independent
certificate layers, not implicit semantics of C.

## 1. Premises and notation

For this model use saturated sublattices (intersection and saturated
sum), rank r, and orthogonally projected quotients. In the Euclidean
case d = minus log covolume. For the source's Hermitian lattices d is
the normalized Arakelov degree, with the fractional ideal norm and the
weighted mean of the Archimedean log norms (Definition 10.4).
This slope sign is opposite to the earlier repository examples.
Assume the standard geometric facts: degree and rank add in short
exact sequences; rank is modular, degree supermodular; strict
inclusion of saturated sublattices raises rank; degrees are bounded
above and attain a maximum at each rank. Nonzero slope is d/r.
Maximum slope is the greatest subobject slope, minimum slope the
least nonzero quotient slope. Use the usual infinite extrema for the
zero object. These geometric premises are not established by this
chapter's graph model.

Let H_t(A)=d(A)-t*r(A). For inclusions use C(A)*C(B).
A graph edge is not a linear map; typed maps and their composite
certificates are separate (VII). Never identify a zero map with O.

## 2. Lemma 10.6: vanishing by a slope gap

Given f:A -> B with mean of the Archimedean log operator norms bounded by c, if the minimum
slope of A is at least t and the maximum slope of B is strictly less
than t-c, a nonzero f would factor through A/ker(f) and im(f):

    C(A)*C(A/ker(f))*C(im(f))*C(B)

The quotient-to-image norm inequality and slope definitions imply
t <= slope(A/ker f) <= slope(im f)+c <= maxSlope(B)+c < t.
Contradiction. The integral-image-versus-saturation degree bound
is part of the geometric input. Lean vanishing_contradiction proves
the ordered arithmetic contradiction (integer slice).

For a saturated B in M, apply this to Y -> M -> M/B, with c=0.
The composite is zero, hence Y is contained in B by the kernel
property. This is a deduction, not an equality rewrite of the
incomplete graph. The typed-map calculus in VII checks analogous
quotient and factorization identities; it is not a proof of the norm
inequality for all lattices.

## 3. Theorem 10.7(a,b): the whole cut, not one diagram

High family H consists of Y with minSlope(Y)>=t, equivalently
H_t(W)<=H_t(Y) for every saturated W<=Y.
Low family L consists of B with maxSlope(M/B)<t, equivalently
H_t(Z)<H_t(B) for every strict saturated Z>B.
The vanishing lemma implies every H member is below every L member.
For finite labels this is one actual category rectangle:

    O*C(H)*C(L)*O - E = C()

E is the frozen reflexive inclusion relation, not the strict chain
diagram. The empty term here is ordinary C(), not literal O or the
formal zero of XXV. The termination operators eliminate the exposed
ports before subtraction, so this is contextual equality.

If F lies in both families, F=join(H)=meet(L). Uniqueness follows
from antisymmetry; Lean cut_unique formalizes the abstract step.

Existence can be reconstructed by a different argument. From the
degree inequality and rank modularity, for meet m=A cap B and
join j=A+B (saturated), H_t(A)+H_t(B)<=H_t(m)+H_t(j).
Two optimizers of score h force both m and j to have score h.
Choose an optimizer F of maximal rank; F join A is also optimal,
so its rank cannot exceed F's rank and strict rank growth forces
F join A=F. Thus F is the greatest optimizer. For W<=F, optimality
gives H_t(F)-H_t(W)>=0; for Z>F, maximal rank gives
H_t(Z)-H_t(F)<0. Additivity gives both required slope conditions.
Lean optimal_pair and greatest_optimizer prove integer score/order
steps with the existence and rank premises explicit.

## 4. Theorem 10.7(c): nesting and maps

The source obtains nesting from the vanishing comparison applied to the
identity; the following is an alternative score argument. Let t>u,
A=F_t, B=F_u, m=A meet B, j=A join B.
The degree and rank inequalities give

    H_t(A)+H_u(B)+(t-u)*(r(A)-r(m)) <= H_t(m)+H_u(j).

Optimality reverses the inequality after dropping the nonnegative
penalty. Hence the rank gap vanishes and A=m<=B. Lean nested_gap
proves the integer penalty implication, not real degree geometry.
At extreme thresholds the stage is zero or M; strict steps raise
rank, so the chain is finite. For any bounded map f:M->N with
log norm <=c, apply the vanishing lemma to F_t(M)->N->N/F_(t-c)(N).
It gives f(F_t(M))<=F_(t-c)(N). With an isometry and its inverse
at c=0 the stages correspond exactly.

## 5. Theorem 10.7(d): alternative proof of the chain bounds

For W<=M and a fixed saturated A, supermodularity gives

    H_t(W) <= H_t(W meet A) + H_t((W join A)/A).

If t exceeds both maximum slopes of A and M/A, the nonzero W
score is negative (at least one component is nonzero). If t is
at most both minimum slopes, each component score is no greater
than its whole-object score, giving H_t(W)<=H_t(M).
Varying t yields maxSlope(M)<=max of the component maxima and
minSlope(M)>=min of the component minima. Iterate along a chain.
Lean split_bound proves the rearrangement; geometric additivity
and slope definitions remain premises.

## 6. Corollary 10.8 and Theorem 10.1

Distinct F_t form 0=F0<...<Fs=M. Each stage is selected on the
interval maxSlope(M/Fi)<t<=minSlope(Fi). Uniqueness and existence
partition thresholds; neighboring endpoints coincide. For
Qi=Fi/Fi-1 let lambda_i be this common endpoint. It is a quotient
of Fi and a subobject of M/Fi-1, so its min and max slopes bound
its slope on either side by lambda_i. All are equal. The quotient
is semistable; the distinct interval endpoints give strictly
decreasing slopes. Conversely any such chain satisfies the two
cut conditions by the chain bounds, so every stage is the unique
cut at a suitable threshold.

Maximizing H_t selects the supporting line of the degree/rank
polygon, with maximal rank selecting its rightmost contact.
Duality reverses the chain and negates slopes using the dual
quotient/subobject isometries (III,VII). A subquotient by two
stages inherits a semistable ordered chain, so uniqueness applies.
These last facts use independent geometric duality/quotient
premises, not graph equations.

For the Euclidean theorem the first stage maximizes degree per
rank; at that maximal threshold the greatest score optimizer
selects the largest such object. Iteration on quotients recovers
the recursive minimum-normalized-determinant definition. In the
cyclotomic module setting the root of unity acts by isometries.
Invariance under it implies invariance under the generated ring;
ranks are multiples of the ring degree and the number of strict
stages is bounded by the module rank. This last assertion assumes
the paper's module and metric hypotheses. No quantum or
cryptographic implementation is included.

## 7. Executable exact score model

A finite powerset with rank cardinality and a supplied integer or
rational supermodular degree table is a small independent model.
For orthogonal lattices with lengths 2^(-d_i), degree in base 2
is additive on coordinate sublattices. Other supermodular tables
are abstract examples, not claimed realizable Euclidean lattices.
We enumerate all rational score crossings and midpoints, not
floating-point samples.

    >>> from lattice_filtration_equations.slope_proof import *
    >>> m=orthogonal_model((3,1,1,-1))
    >>> m.chain()
    (0, 1, 7, 15)
    >>> m.verify()
    True
    >>> a,b=m.chain_terms()
    >>> context_equal(a,b),len(b.operations)
    (True, 6)

The labels are bitmasks, so 7 is the first three axes. The rank
sequence 0,1,3,4 agrees with the existing exact orthogonal solver.
The scale-independent control is checked in unit tests. Tied
slopes are merged rather than resolved by arbitrary tie-breaking.

A genuinely nonmodular abstract degree table is (0,3,1,6).
At threshold 3 three objects tie; the greatest one is selected.

    >>> m=ScoreModel((0,3,1,6))
    >>> m.optimizers(3),m.stage(3),m.chain()
    ((0, 1, 3), 3, (0, 3))
    >>> m.verify()
    True

The raw inclusion graph residual is weaker than the low condition:

    >>> h,l=m.cut(4)
    >>> h,l,m.residual(h)
    ((0,), (0, 1, 3), (0, 1, 2, 3))

The singleton 2 has a strictly better full superset, so is not low.
At the tie threshold the residual and low family coincide:

    >>> h,l=m.cut(3)
    >>> h,l,m.residual(h)
    ((0, 1, 3), (3,), (3,))

The residual always yields the upper cone of F, not a general
certificate of quotient slope. An independent example with
additive degrees (3,1) and threshold 2 illustrates that an upper
cone can coincide with the low family. A counterexample instead
uses a nonmodular degree with a strict increase in score above
a non-optimal upper bound.

    >>> m=ScoreModel((0,0,0,3))
    >>> m.cut(2)
    ((0,), (0, 3))
    >>> m.residual((0,))
    (0, 1, 2, 3)

Here the singleton scores are -2 and the full score is -1;
each singleton has a strictly better strict superset, so neither
is low. The rectangle cap cannot prove the missing numerical
condition. Negative supermodularity is rejected:

    >>> ScoreModel((0,2,2,1))
    Traceback (most recent call last):
    ...
    ValueError: Degree is not supermodular

## 8. Category algebra payoff and limits

For n distinct stages, explicit pairwise strict inclusions have
n(n-1)/2 edges. The optional-factor expression

    C(F0)*(C(F1)+I)*...*(C(F_(n-2))+I)*C(F_(n-1))

has linear syntactic size and the same frozen connections. The
raw expanded sum generally has different exposed boundaries;
the verified comparison terminates both sides with O. The
library still materializes the edges: no runtime reduction is
implied. This is a real graph identity, not proof of semistability.

The rectangle residual solves a finite graph inequality by
testing columns with the actual original operations, a special
case of the XXVI residual calculus. Its greatest solution is
the upper cone of F. It does not generally recover the low
family, as the counterexample shows. The score-maximization
argument derives the entire nested chain; it belongs to
ordinary ordered optimization, not exclusively category algebra.
This comparison is essential: the graph notation clarifies the
universal relation and compacts the output; the numerical
inequalities do the difficult mathematical work. No established
advantage over direct set/poset optimization, general lattice
discovery, or simplification of the full Anthropic proof.

Run python -m lattice_filtration_equations.slope_proof,
python -m doctest -v doc/slope-proof-translation.md, unit tests,
and lake build. The Lean file is a conditional integer/graph
slice; it does not reprove Anthropic's real or module-lattice
theorems or verify Python correspondence.

**Python example source:** [`slope_proof.py`](../src/lattice_filtration_equations/slope_proof.py)
