# CLVI — Composing finite action-groupoid spans

A path can pass through two *different* middle objects that are isomorphic. It can also pass through a *single* middle object in several ways, one for each automorphism. The weak pullback retains the actual arrow used for gluing.

Consider a middle set with one fixed point $f$ and two points $l,r$ exchanged by an involution. Take two discrete input and output labels, one for each orbit. The first span chooses $f,l$, and the second chooses $f,r$. Both apices are discrete and have one object per label.

| Pair of middle representatives | Middle arrows | Composite coefficient |
| --- | --- | --- |
| $f$ to $f$ | Identity and the involution | 2 |
| $l$ to $r$ | The involution | 1 |
| A fixed point and a free point | None | 0 |

Requiring equality of representatives would give diagonal entries 1 and 0. Matching orbit names once each gives 1 and 1. The actual operator has entries 2 and 1. Compared with matching orbit names, its largest integral agreement domain is the line of inputs with first coordinate zero.

## Objects, arrows and the two legs

For an action of a finite group $G$ on a set $U$, an arrow at $u$ is a group element carrying $u$ to its target. The automorphisms of $u$ form its stabilizer. Even a generator acting as the identity permutation contributes an arrow if it is nonidentity in $G$. Isomorphism classes are orbits. A span consists of two functors from a common apex. Here each functor is an equivariant object map together with a homomorphism of acting groups.

Write the two spans as $X\leftarrow S\rightarrow Y$ and $Y\leftarrow T\rightarrow Z$, and the two inner legs as $q,r$. The composite apex has objects $(s,h,t)$ where $h:q(s)\to r(t)$. A pair of apex arrows $(u,v)$ carries this triple to the one with endpoints $us,vt$ and middle arrow

```math
h'=r(v)h q(u)^{-1}.
```

This formula is forced by the commutative square $h'q(u)=r(v)h$. Thus the composite apex is itself an action groupoid, for the product of the two apex groups. Projecting each triple and its arrows onto the outer endpoints gives the composite span. The construction also exhibits the weak universal property: a functor from a test groupoid into this apex amounts to a pair of functors into $S,T$ together with a natural isomorphism between their images in $Y$. The components give the middle arrows; naturality gives exactly the square above. Natural transformations between such data are compatible pairs.

The implementation uses products of cyclic groups of order two. A homomorphism is fixed by the images of the generators and a group element is encoded by a bit mask. The formula for $h'$ reduces to adding the three masks by XOR. Generator permutations must be commuting involutions, and both legs check equivariance. The code constructs the product action on the triples, so a composite can be composed again. Rebracketing can change the presentation of the apex. The checked equality for rebracketed paths is equality of operators.

## From the span to a weighted kernel

Use the full-inverse-image coordinates of Baez, Hoffnung and Walker. An input coordinate is indexed by an isomorphism class $[x]$. Let $a_x$ denote its automorphism order and $a_s$ the order at an apex representative. For fixed endpoints the kernel entries and operator coefficients are

```math
K_{yx}=\sum_{[s]\mapsto([x],[y])}\frac{1}{a_s},
\qquad M_{yx}=a_x K_{yx}.
```

The sum has one term per **apex orbit**. In the existing WeightedKernel API this makes the source coordinate weight $a_x$. The groupoid cardinality contribution of an apex orbit is its reciprocal automorphism order. These weights occur in different places. The identity span has kernel entry $1/a_x$ on the diagonal and evaluates to the identity matrix.

Here is a direct proof of composition for the implemented actions. Let the apex group orders be $g_S,g_T$. The cardinality of a finite action groupoid is the number of its objects divided by the acting group order, by orbit-stabilizer. For fixed apex orbits over a common middle orbit $[y]$, there are $g_S/a_s$ choices of $s$, $g_T/a_t$ choices of $t$, and exactly $a_y$ arrows between their middle objects. Dividing by $g_Sg_T$ gives $a_y/(a_s a_t)$. Sum over the pairs of apex orbits and multiply by the outer source order to get the product of the two operator matrices. This proves the formula even when the apex action identifies different choices of the gluing arrow.

```pycon
>>> from lattice_filtration_equations.action_spans import mixed_middle
>>> from lattice_filtration_equations.weighted_kernels import WeightedKernel
>>> a, b = mixed_middle()
>>> weak = a.then(b)
>>> weak.left.source.labels
('0,0,0', '0,1,0', '1,1,1')
>>> k = weak.kernel()
>>> k.operator
((Fraction(2, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)))
>>> k == a.kernel().then(b.kernel()), k.agreement(WeightedKernel.identity(k.source)).rank
(True, 1)

```

## What evaluation forgets

Consider one-object groupoids with trivial outer groups, middle group of order four $(C_2)^2$, and each apex group of order two. The two inner homomorphisms send their generators to masks $i,j$. There are four middle arrows. The product apex group acts on them by translations generated by $i,j$.

| Dimension of their span over the two-element field | Composite apex orbits | Stabilizer order per orbit | Cardinality |
| --- | ---: | ---: | ---: |
| 0 | 4 | 4 | 1 |
| 1 | 2 | 2 | 1 |
| 2 | 1 | 1 | 1 |

All sixteen choices of the two images are tested. Different rows give inequivalent apices because equivalence preserves isomorphism classes. Yet every resulting scalar operator is 1, so even equality on the entire input lattice cannot recover the correspondence. This gives a concrete limit to what a category-equations certificate for evaluated paths establishes.

Swapping span legs transposes the kernel entries. If $D_X,D_Y$ are the diagonal automorphism-order matrices, the reverse operator is $D_X^{-1}M^tD_Y$. It is the adjoint for the coordinate pairings with these weights. In the mixed example the forward operator of the first span is the identity matrix between two different measured charts; its reverse has diagonal entries 2 and 1. A pairing calculation alone supplies no unit or counit for an adjunction between functors.

## Scope, evidence and sources

The groupoid cardinality, weak pullback and linearization are established constructions. See section 2 for the weak pullback, Theorem 36 for the matrix formula, Lemma 42 for identity and Lemma 44 for composition. The normalization is tied to these coordinates. [Baez, Hoffnung and Walker, *Higher-Dimensional Algebra VII: Groupoidification*](https://math.ucr.edu/home/baez/hda7.pdf)

The software supports finite, possibly ineffective elementary abelian two-group actions and the equivariant functors described above. Empty apices give a zero matrix; operator endpoints must be nonempty. The candidate budget counts object pairs times the middle group order, before checking which arrows join the endpoints. It is an enumeration bound. The Lean lemmas check the binary commuting-square transport rule and its trivial-image specialization. The general groupoid theorem, the Python orbit algorithm and genuine automorphic correspondences are outside this local formalization.

Run `python -m lattice_filtration_equations.action_spans`.

## A nonabelian check and the first finite Hecke relation

Let $G=S_3$, with $H$ its order-two subgroup fixing the third letter. Take both outer groupoids to be points, the middle groupoid to be $BG$, and both apex groupoids to be $BH$ with the inclusion into $BG$. Now gluing arrows are the six actual permutations. The product group acts by $g\mapsto kgh^{-1}$ for $h,k\in H$. Its orbits are double cosets. A stabilizing pair must satisfy $k=ghg^{-1}$, so its order is that of $H\cap g^{-1}Hg$. The two arrows in $H$ form one orbit with stabilizer order two. The other four form an orbit with trivial stabilizer. The composite scalar is $1/2+1=3/2$. Computing on the two spans separately gives $1/2$ and $6/2=3$. Their product has integral-source index two.

This direct permutation enumeration uses ordinary noncommutative composition. The binary-action constructor above only implements elementary abelian groups.

```pycon
>>> from itertools import permutations, product
>>> from fractions import Fraction as F
>>> group = tuple(permutations(range(3)))
>>> subgroup = tuple(g for g in group if g[2] == 2)
>>> def mul(g, h):
...     return tuple(g[h[i]] for i in range(3))
>>> def orbit(g):
...     return frozenset(mul(k, mul(g,h)) for h,k in product(subgroup,repeat=2))
>>> # Here h = h inverse because each subgroup element has order at most two.
>>> double_cosets = {orbit(g) for g in group}
>>> def stabilizer(g):
...     return sum(mul(k,g) == mul(g,h) for h,k in product(subgroup,repeat=2))
>>> sorted((len(o), stabilizer(min(o))) for o in double_cosets)
[(2, 2), (4, 1)]
>>> sum(F(1,stabilizer(min(o))) for o in double_cosets)
Fraction(3, 2)

```

The same pair $(G,H)$ gives a different operator question on the three cosets $G/H$. Equivariant kernels on ordered pairs of cosets are constant on the diagonal and off-diagonal orbits. With counting measure, the off-diagonal kernel $A$ sends a function at each point to the sum of its values at the other two. There are two length-two paths back to the starting point and one to each different endpoint. Thus $A^2=2I+A$. Its entries are integral on the entire input lattice.

```pycon
>>> from lattice_filtration_equations.weighted_kernels import MeasuredSet
>>> flags = MeasuredSet("lines", ("e1","e2","e1+e2"), (1,1,1))
>>> adjacency = WeightedKernel(flags, flags, tuple(tuple(int(i!=j) for j in range(3)) for i in range(3)))
>>> square = adjacency.then(adjacency)
>>> square.operator == tuple(tuple(2 if i==j else 1 for j in range(3)) for i in range(3))
True
>>> square.integral_source().index
1

```

This is the rank-one finite flag Hecke example at field size two. Indeed $\mathrm{GL}_2(\mathbb F_2)$ acts faithfully on its three lines, since every line has a unique nonzero vector. Its order is $(4-1)(4-2)=6$, so this action identifies it with $S_3$ and the line stabilizer with $H$. The coset operator acts on the permutation representation and uses counting measure on the three flags. The scalar $3/2$ above instead integrates the weak pullback of two one-object groupoid spans. Their distinct endpoint spaces and normalizations explain why the scalar and the Hecke relation answer different questions. See section 4.2 of the cited source for the general finite-flag construction.
