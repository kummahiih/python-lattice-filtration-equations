# LXXXII. Exact lattice geometry through symbolic cuts and signed category equations

## 1. A shortest vector from a category expression

    >>> from fractions import Fraction as F
    >>> from category_equations import from_operator
    >>> from lattice_filtration_equations.symbolic_group_lattice import (
    ...     GeneratorGroup as G, GroupVector, symbolic_group_lattice as lattice)
    >>> I, O, C = from_operator(lambda a, b: None)
    >>> A, B = G("A", 2), G("B", 3)
    >>> L = lattice(C(A)*C(B), regularizer=F(1,10))
    >>> w = L.shortest_witness()
    >>> w.squared, len(w.vector.constants), len(w.vector.corrections)
    (Fraction(1, 2), 2, 0)
    >>> L.cancels(w.vector), L.is_primitive(w.vector)
    (True, True)
    >>> Q = L.kernel_quotient()
    >>> Q.kernel_rank, Q.rank, Q.shortest_squared()
    (1, 4, Fraction(52, 25))
    >>> Q.same_class(w.vector, {})
    True

The shortest original vector has value 1 on A and -1 on B, up to a
common sign. This is not a shortest nonzero quotient class: it is
the zero class. The quotient minimum instead has a singleton
representative. The input is the ordinary category product, not
a graph reconstructed from a Gram calculation.

We retain the [LXXXI](symbolic-group-lattice.md) contract: positive
integer sizes, disjoint namespaces, positive exact rational regularizer
and directed block weights. Addition is set union; the reverse direction
is a distinct feature whose weight adds. Subtraction removes connections,
not generator coordinates. Explicit groups retain isolated generators.
Self-group blocks and conflicting namespaces are rejected. Interfaces
and connector callbacks are not metric operations. No expanded
generator, pair-feature or full Gram matrix is constructed in the solver.

## 2. Signed levels without bipartiteness

Let the pair weight be nonnegative and let the regularizer $r\gt 0$.
Here and in this section indices refer to individual formal generators;
the expanded graph is used only in the proof. The energy is

$$
E(x)=r\sum_i x_i^2+\sum_{i\lt j}w_{ij}(x_i+x_j)^2.
$$

For integral $x$, take the signed levels

$$
z_i^{(k)}=\mathrm{sgn}(x_i)\mathbf{1}_{\lvert x_i\rvert\ge k}.
$$

Here $k$ ranges over the positive integers.
Their sum is $x$. For one coordinate the sum of the level squares is
$\lvert x_i\rvert\le x_i^2$. For a pair put
$m=\min(\lvert x_i\rvert,\lvert x_j\rvert)$ and let
$t=\lvert\lvert x_i\rvert-\lvert x_j\rvert\rvert$.
Equal signs contribute 4 at each common level and 1 at each excess
level. The difference between the pair square and the sum of level
squares is

$$
(2m+t)^2-4m-t=4m(m-1)+4mt+t(t-1)\ge0.
$$

For opposite signs common levels cancel, giving the difference
$t^2-t\ge0$. Both negative signs give exactly the same squares;
zero coordinates are covered by $m=0$. All magnitudes are integers.
Multiplying by the nonnegative weights and summing proves

$$
E(x)\ge\sum_{k\ge1}E(z^{(k)}).
$$

A nonzero shortest vector exists since the regularizer is positive.
Every nonzero level has positive energy at least the minimum.
A shortest integral vector therefore cannot have two nonzero levels.
In particular a shortest vector has ternary coefficients
$-1,0,1$ without assuming a global bipartite gauge.

The hypothesis is essential. For the different form
$E'(x,y)=(2x-y)^2+(x^2+y^2)/10$, the vector $(1,2)$ costs $1/2$,
but the levels $(1,1),(0,1)$ cost $6/5$ and $11/10$.
Even the best nonzero ternary vector costs $11/10$.
This is not a general shortest-vector theorem for arbitrary Gram forms.

## 3. Round a signed group, not its expanded coordinates

In group i let $a_i,b_i$ count positive and negative entries of a
ternary vector, $s_i=a_i-b_i$, $t_i=a_i+b_i$. The zero count is
$n_i-t_i$. Write $w_{ij}$ for combined undirected block weights,
zero for absent blocks, and $d_i=r+\sum_j n_jw_{ij}$.
The Cartesian bilinear factorization of LXXXI gives

$$
E(x)=\sum_i d_it_i+2\sum_{i\lt j}w_{ij}s_is_j.
$$

Alternatively the pair block alone has the equal-sign contribution
$4(a_i a_j+b_i b_j)$, the nonzero/zero contributions
$t_i(n_j-t_j)+(n_i-t_i)t_j$, and zero contribution from opposite
signs. Expanding yields $n_jt_i+n_it_j+2s_is_j$.

Holding other groups fixed makes the objective affine in $(a_i,b_i)$.
Its integer triangle has vertices $(0,0),(n_i,0),(0,n_i)$.
The original point is a convex combination of these vertices,
so one of the vertices has energy no greater. If any other group is
nonzero, the chosen vertex keeps the total vector nonzero. If only
this group remains nonzero, its energy is $d_it_i$, minimized by
one generator. Starting from a global minimum, round each non-vertex
group while another group is nonzero, or terminate with the singleton.
Each step preserves minimality and reduces the number of unrounded
groups. Thus an exact minimum is attained by a singleton or a
signed whole-group assignment.

For the latter, assign group constants
$\epsilon_i\in\lbrace-1,0,1\rbrace$. The only objective needed is

$$
E(\epsilon)=r\sum_i n_i\epsilon_i^2+
\sum_{i\lt j}n_i n_jw_{ij}(\epsilon_i+\epsilon_j)^2.
$$

A group can have billions of coordinates; its feasible triangle is
used for the proof, not enumerated. The number of groups, not the
expanded rank, governs the remaining signed optimization.

If $S$ denotes the nonzero groups, this same identity can be written

$$
E(\epsilon)=F_L(S)+
4\sum_{i\lt j,\epsilon_i=\epsilon_j\ne0}
n_i n_jw_{ij},
$$

where $F_L(S)$ is the unsigned support boundary plus regularizer.
This is an additional shortcut: ignoring the frustration term gives
a certified lower bound, even for an odd-cycle graph. A singleton
whose energy is at most that bound is globally optimal.
When the graph is bipartite a fixed sign coloring cancels every
internal supported edge, so every support attains its bound.

## 4. Two exact global cuts

Let $N_S=\sum_{i\in S}n_i$, and $n=\sum_i n_i$ for a nontrivial
connected bipartite component. Its signs give an integral isometry
to the Laplacian gauge. The preceding theorem handles the original
minimum; for the quotient, the LXXXI level-set proof subtracts the
minimum signed-gauge coefficient and reduces to a proper nonempty
indicator. Rounding each count to an endpoint works because the
cut is affine in that count, and the quotient variance term is
separately concave. The only possible boundary exceptions are
singletons and complementary singletons. The quotient minimum
therefore compares these singleton types with proper whole-group cuts.

For the original metric put an anchor outside the group graph and
give it an edge to group i of capacity $rn_i$. Original block
capacities are $n_i n_j w_{ij}$. Every nontrivial augmented cut has
a uniquely determined nonempty side not containing the anchor.
Conversely every nonempty group support is that side of a cut.
Its capacity is exactly

$$
F_L(S)=\sum_{i\in S,\ j\notin S}n_i n_jw_{ij}+rN_S.
$$

The anchor is not a generator, has no coefficient, adds no pair
feature and does not change the lattice. Cutting off the anchor
alone permits the full group set as required.

In the quotient gauge the penalty is $rN_S(n-N_S)/n$.
Because the sum of the products of sizes across the cut is
$N_S(n-N_S)$, give every distinct pair of group vertices capacity

$$
c_{ij}=n_i n_j(w_{ij}+r/n).
$$

Their cut weight is exactly

$$
F_Q(S)=\sum_{i\in S,\ j\notin S}n_i n_jw_{ij}
+\frac{rN_S(n-N_S)}{n}.
$$

Now no anchor is present; only nonempty proper group subsets occur.
Complementary supports have equal capacity. Their signed indicators
sum to the kernel relation and hence represent negatives of the same
quotient class. Use whichever side requires fewer group constants;
this reduces witness size without changing its norm. Singleton generators have costs $d_i$ and $d_i-r/n$
in the original and quotient metrics. Complementary singleton
generators give the same quotient energy. A connected component
with an edge has at least two groups and two generators. Isolated
groups are handled separately below, not by an artificial cut of
a one-vertex quotient graph.

All capacities are nonnegative rational numbers. The implementation
takes the LCM of denominators, performs all phase additions and
comparisons on integers, and divides the winning capacity by that
scale. Unequal sizes and rational weights therefore need no tolerance
or rounding. It uses [Stoer-Wagner's deterministic minimum-cut
algorithm](https://doi.org/10.1145/263867.263872) on the small group
graph. In each phase maximum-adjacency search selects the remaining
vertex with greatest total capacity to the already selected set.
The last two vertices are s and t. The cut isolating t is a minimum
s-t cut: for any s-t separating cut, consider the selected vertices
that change sides from their predecessor. At the first such vertex
its accumulated adjacency lies entirely across the fixed cut.
For each subsequent change-of-side vertex v, the adjacency to the
prefix before the preceding change u is bounded by u's adjacency
at the time u was chosen (maximum adjacency choice). The additional
adjacency from u through the predecessor of v lies across the cut.
Induction bounds v's accumulated adjacency by the cut capacity
inside the prefix including v. The last vertex t changes side
from s, proving the phase claim. Contract s,t by summing capacities;
all cuts not separating them survive with identical weights.
The best phase cut is thus a global minimum. Store the original
group indices of contracted parts to recover a witness. Ties are
deterministic by group order.

The dense group-level implementation uses $O(g^3)$ integer additions
and comparisons and $O(g^2)$ capacity slots, for g group vertices
(plus one anchor if applicable). These are not bit complexity bounds:
the denominator LCM and intermediate sums can have large bit lengths.
The regularizer generally makes quotient group capacities dense,
but neither solver builds expanded Gram entries. The old
`shortest_squared_reference` retains independent exponential group
enumeration for small connected bipartite graphs. Uniform complete
bipartite families keep the LXXXI closed form and allocate no cut graph.

## 5. Odd cycles: exact search, not an ordinary cut

    >>> A, B, D = (G(s,1) for s in "ABD")
    >>> T = lattice(C(A)*C(B)+C(B)*C(D)+C(D)*C(A),
    ...             weights={(A,B):10,(B,D):10,(D,A):1}, regularizer=F(1,10))
    >>> w = T.shortest_witness()
    >>> w.squared, tuple(w.vector.constants[g] for g in (A,B,D))
    (Fraction(43, 10), (1, -1, 1))
    >>> T.kernel_quotient().kernel_rank, T.norm_squared(w.vector)
    (0, Fraction(43, 10))

Every proper nonempty support has boundary weight at least 11.
On full support one triangle edge must join equal signs; frustrating
the weak edge costs 4 instead of 40. The regularizer adds 3/10.
Hence the signed vector above is globally shortest, while an
unsigned positive union cannot attain it.

A tempting binary double-cover relaxation has vertices $i^+,i^-$,
edges $i^+j^-,i^-j^+$ each of capacity $n_i n_jw_{ij}$, and anchor
edges of capacity $rn_i$ to each copy. Select at most one copy for
each occupied group. Opposite signs cost zero, one occupied endpoint
costs the original boundary weight, but equal occupied signs cost
only twice the weight, not four times. In the example the relaxed
cut selecting A+, B-, D+ has capacity 23/10, strictly below 43/10.
Even the at-most-one condition does not repair this loss. Without
that condition a binary cut may also select both copies of a group.
A support-only cut omits frustration entirely; its value on the
full triangle support is 3/10. These are lower bounds, not exact
signed-vector certificates.

The solver first uses the anchored support bound, and if it does
not certify a singleton, searches ternary whole-group assignments.
A depth-first branch fixes group constants in order, discards the
global sign duplicate by making the first nonzero sign positive,
and accumulates only nonnegative terms already determined
(regularizer and pair blocks with both endpoints fixed).
Once that partial cost meets or exceeds the attained upper bound,
no completion can improve it. Otherwise every remaining branch is
visited. This is exact branch and bound; the worst-case count is
exponential in the number of groups. A configurable group budget
(default 16) raises an error rather than returning an unproved
candidate when exact search is not supported. A successful support
bound can avoid that budget entirely. A nonbipartite component
has no projected incidence relations, so the same solver applies
to its unchanged quotient component.

An alternative integer model uses two binary variables per group
for the positive and negative choice, with their sum at most one.
Substitution into the signed energy gives a quadratic integer
optimization problem with a nonempty support constraint.
For a fixed full support the sign choice is weighted Max-Cut
(complementary to the weight of frustrated edges); this does not
by itself prove hardness of the unrestricted shortest-vector
problem, but explains why ordinary submodular cuts do not settle
general signed choices. Exhaustive ternary enumeration is a simple
independent reference. Neither heuristic sign optimization nor a
continuous or cut relaxation is used as a global optimality proof.

## 6. Multiple primitive incidence relations

    >>> A, B, D, E, Z = G("A",2), G("B",3), G("D",1), G("E",2), G("Z",10**9)
    >>> L = lattice(C(A)*C(B)+C(D)*C(E), groups=(A,B,D,E,Z))
    >>> Q = L.kernel_quotient()
    >>> Q.kernel_rank, Q.rank, len(Q.kernel_basis)
    (1000000002, 6, 3)
    >>> Q.kernel_gram_factors
    ((Fraction(5, 1), 1), (Fraction(3, 1), 1), (Fraction(1, 1), 1000000000))
    >>> L.shortest_squared(), Q.shortest_squared()
    (Fraction(1, 1), Fraction(5, 3))
    >>> Q.determinant().evaluate()
    Fraction(576, 5)

The unregularized feature map requires $x_u+x_v=0$ on every
expanded pair. For a connected group component with an edge,
each group is constant in the kernel: compare two generators in
that group with any common neighbor. Along edges constants must
alternate sign. Thus a bipartite component has one signed
constant line; a nonbipartite component has none. For an isolated
group of size m there are no constraints at all, so the kernel
rank is m, not one. Its primitive basis is the coordinate identity,
stored as a `CoordinateKernelBlock` descriptor supporting individual
index queries, never a list of m basis vectors.

Let $\mathcal B$ be the nontrivial bipartite components and
$\mathcal I$ the isolated groups. For each $C\in\mathcal B$ let
$v_C$ be its signed indicator, $n_C$ its total size, and
$S_C(x)=\sum_{g\in C}\sigma_g S_g(x)$ its signed coefficient sum.
Then the full incidence-kernel rank is

$$
k=\lvert\mathcal B\rvert+\sum_{g\in\mathcal I}n_g.
$$

The basis has disjoint coordinate supports between components.
The Gram matrix of this kernel sublattice is diagonal, with entries
$rn_C$ and isolated blocks $rI_{n_g}$, represented as scalar/exponent
pairs. Saturation follows either from being the integer kernel of an
integer linear incidence map or by completing each signed line to
an integral basis using its unit pivot and adjoining the full
isolated coordinate bases. The regularized lattice itself is positive
definite and has no kernel.

The quotient is the orthogonal projection by the real span of these
relations. Orthogonal component decomposition is an integral
direct sum because it partitions the original coordinate basis;
this is distinct from the generally nonsaturated sum of zero-sum
and group-constant sublattices within a component. Write $D_g(x,y)$
for the ordinary group dot product. The quotient pairing is

$$
B_Q(x,y)=B_L(x,y)
-r\sum_{C\in\mathcal B}\frac{S_C(x)S_C(y)}{n_C}
-r\sum_{g\in\mathcal I}D_g(x,y).
$$

The regularized pairing of $x$ with $v_C$ is $rS_C(x)$ and its
squared norm is $rn_C$; disjoint supports make the projections
independent. The isolated projection simply deletes that entire
component. In particular the quotient has cross terms inside a
bipartite group even where the original Gram had none.

Each primitive signed line has a unit pivot. Subtract the pivot
coefficient times the signed line with the appropriate sign to
obtain an integral representative with that pivot zero; discard
isolated components. This gives an integral coordinate chart for
the quotient classes. The projected metric is positive definite
on that chart. Its determinant follows from the Schur complement
in the basis consisting of kernel basis and the kept coordinate
vectors. Since this basis is unimodular,

$$
\det G_Q=
\frac{\det G_L}{\prod_{C\in\mathcal B}(rn_C)
\prod_{g\in\mathcal I}r^{n_g}}.
$$

Compute component determinant factors separately using the existing
LXXXI small constant Gram and scalar zero-sum factors. The isolated
component contributes nothing to the quotient factor list, so
even a huge isolated group with rational r does not require
forming or canceling huge powers. All components with edges
are handled by the same formulas; odd components require no
division by a kernel determinant. The zero-dimensional quotient
has determinant 1, all classes zero, and no nonzero shortest
vector (the API raises rather than reporting norm zero).
The original and quotient shortest norms are the minimum of the
positive-dimensional component minima. No combination across
orthogonal components can improve that value. In the original lattice
a single isolated generator already attains the universal lower bound
$r$: every nonzero integral vector has ordinary coordinate square
sum at least one. The solver returns it before searching other
components, even when their signed-search budgets would be exceeded.

The previous `quotient()` method retains its connected bipartite
contract for compatibility, including its single pivot attribute.
Use `kernel_quotient()` for all components and the entire kernel.

## 7. A reusable symbolic witness

A `ShortestWitness` contains the attained squared norm and a
`GroupVector` with constants and sparse corrections. The returned
method identifies a singleton, complete bipartite kernel, exact
cut, support-bound certificate, or signed branch and bound.
For a cut we recover the signed group indicators; for a singleton
only one index is stored. The witness stores no expanded entries.
Its norm and its bilinear pairing with another witness use the
same LXXXI sums and dot products. Orthogonality is exactly zero
pairing. `cancels()` checks that each pair-feature sum of squares
vanishes; the norm may still be positive from the regularizer.
`same_class(x,y)` checks that the quotient squared distance is
zero. `coordinates()` gives the pivot chart above.

Primitivity in the original coordinate lattice is equivalent to
gcd of all actual integral coefficients equal to 1. For a group
with corrections, take the gcd of the corrected values and also
the constant value if any uncorrected coordinate remains. This
uses only stored descriptors. In the quotient chart use the same
gcd rule after eliminating the pivots and isolated components;
zero is not primitive. Integrality is checked before projecting
when testing quotient primitivity. Every nonzero shortest vector
is primitive, since a proper integer multiple has larger norm.
In the original lattice, a signed whole-group or singleton
witness is visibly primitive. In a connected bipartite quotient
a nonempty proper cut has two gauge values whose difference is a
unit, so its pivot chart is primitive as well.

    >>> v = Q.shortest_witness().vector
    >>> Q.is_primitive(v), Q.same_class(v,Q.coordinates(v))
    (True, True)
    >>> L.is_primitive(GroupVector({A:2,B:-2}))
    False

Checking a witness norm only certifies attainment, not global
optimality. Global optimality relies on the structural reductions,
the minimum-cut phase argument or completed branch and bound.
The group-vector notation is preferable to a category equation for
the coefficients: the latter has set union, not signed vector sum.
The two notations have different jobs.

## 8. Category operations and reuse

Adding a positive block of weight increment $\delta$ increases
two diagonal scalars, by $\delta n_b$ and $\delta n_a$. Write H
for the small Gram on integral group indicators, and u for the
group vector $e_a+e_b$. Then

$$
H'=H+\delta n_a n_b uu^T.
$$

The ordinary determinant lemma, together with the scalar factors
for the zero-sum spaces, yields

$$
\frac{\det G'}{\det G}=
(1+\delta n_a n_b u^TH^{-1}u)
\left(\frac{d'_a}{d_a}\right)^{n_a-1}
\left(\frac{d'_b}{d_b}\right)^{n_b-1}.
$$

H is positive definite for positive r. This formula applies to
removal as well if the resulting combined weight is nonnegative;
it uses a group-level solve and no expanded matrix. If adding a
bridge between components, the H solve separates into the two
old component solves. The formula is derived here and independently
tested on small data; a cached dynamic factorization is not implemented.
Quotient determinants additionally divide by the new kernel Gram
determinant, which may have a different rank.

A bridge between two nontrivial bipartite components lowers the
kernel rank from two to one; between a bipartite component and an
odd component it lowers it from one to zero. Two odd components
have no relation to lose. When an isolated group acquires an edge,
its former contribution was its entire size, not one. Adding an
edge within one bipartite component either respects its coloring
and keeps the line, or creates an odd cycle and destroys it.
A redundant directed connection has zero increment under set
union; a reverse connection adds a feature. Removing a bridge may
restore the separate relations. With the same coordinate basis,
positive block addition increases every original squared norm and
cannot decrease the shortest norm; removal gives the reverse
inequality. If the incidence kernel is unchanged, its projection
correction is unchanged and the same comparison holds in the
quotient. If the kernel changes, its quotient need not have the
same rank or class space.

Nonadjacent groups with equal combined weighted neighborhoods can
merge by adding their sizes. All coordinate diagonal and mixed
entries are preserved under the coordinate permutation that
identifies the disjoint union with the merged namespace, proving
integral isometry. Adjacency between the merged groups would
create an unsupported internal block. Equal weighted degrees alone
do not suffice. Equal directed weighted neighborhoods suffice to
preserve the directed feature construction as well; combined
metric equality need not preserve directed features or typed maps.
Splitting a group with inherited block weights reverses this
isometry and permits a local perturbation of a singleton without
expanding the other coordinates. A coordinate restriction inherits
the incident diagonal from removed coordinates; deleting category
connections is not restriction. Further arbitrary primitive
projections need a new metric rule; the pair-feature signed-level
theorem is not automatically inherited after a non-incidence
projection.

## 9. Competing formulations and costs

The dependency chain is the category term and metadata, combined
weighted blocks and diagonals, then group moments, components,
and either the cut or signed objective. Determinants reuse the
same blocks and diagonals; a quotient reuses component signs and
moments. No second conventional construction is used as input.
The only full matrices occur in explicitly small independent tests.

An equally strong conventional starting point is a symbolic
weighted signless Laplacian on a blow-up graph, with regularizer
$rI$, and its equitable partition. It has the same zero-sum
scalar spaces and small constant Gram. Bipartite switching gives
the usual Laplacian. Graph cuts, signed integer optimization and
the determinant lemma are standard tools and work just as well
on that symbolic graph. A factored bilinear form or lazy metric
oracle gives the same query costs. A bare dense baseline would
hide these shortcuts and is not a fair comparison.

The category rectangle `C(A,B)*C(D,E)` expresses the four block
connections directly; a conventional weighted biclique descriptor
is equally compact. The original set algebra gives a compositional
way to specify unions, differences and directed rectangles before
geometry is interpreted. Its role is to replace explicit incidence
construction, Gram construction and a separate manually specified
group partition; it does not replace the required algebraic
proofs. The signed reduction is a fact about the pair-feature
form, not a result unique to category notation. No universal
compression advantage or general polynomial-time SVP is claimed.

Run `python -m lattice_filtration_equations.symbolic_group_examples`.
The added benchmark constructs four dense bipartite regions with
unequal sizes near five million, splits one group into a singleton
and remainder, and perturbs one block weight. Three weak bridges
join the regions in the connected case. In the disconnected case
those bridges are absent; a weakly frustrated odd triangle and a
hundred-million-generator isolated group are included instead.
The benchmark reports the logical rank, directed pair-feature
count (the private regularizers add one logical feature per generator),
retained group descriptors, exact capacity and norm bit
lengths, group-cut additions and comparisons, branch visits and
settled edge terms, and compressed witness size. It measures
elapsed wall time and peak Python allocation under tracemalloc
separately for construction and shortest queries. The timings
include tracing overhead, and the peaks are not process RSS.
Equation spelling length and explicit metadata length in characters
are recorded separately, not optimal description lengths.
No determinant powers are expanded in the large examples.

For overlapping smaller paths the benchmark compares the existing
group-subset reference with the cut solver on the same models
and checks equal exact answers. It reports subset counts and edge
boundary tests separately from cut additions/comparisons, rather
than conflating these counts with CPU time. The uniform complete
family bypasses both search procedures.

### Recorded measurements

The following values come from the Python 3.12 job of
[push run 47382626326](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47382626326/job/145214482748),
code checkpoint `562057b003222445c59d9b0fcdbeb6a35f029ed1`.
This is one CI observation, not a hardware-independent performance bound.

| Construction | Connected | Disconnected |
|---|---:|---:|
| Logical rank | 1000019900 | 1400019903 |
| Logical pair features | 62577490157200000 | 92502488132172502 |
| Groups / diagonal scalars | 201 / 201 | 205 / 205 |
| Directed / combined blocks | 2528 / 2528 | 2528 / 2528 |
| Incidence kernel rank | 1 | 100000004 |
| Quotient rank | 1000019899 | 1300019899 |
| Expanded generators / pair features / full Gram entries | 0 / 0 / 0 | 0 / 0 / 0 |
| Equation / metadata characters | 1307 / 2736 | 1307 / 2745 |
| Construction seconds with tracing | 0.070243 | 0.068099 |
| Peak construction Python bytes | 1866131 | 1582499 |

| Query | Exact squared norm | Seconds with tracing | Peak query Python bytes | Constants / corrections | Numerator / denominator bits |
|---|---|---:|---:|---:|---:|
| Connected original | `2020010100001/800000000000` | 4.482716 | 3725140 | 51 / 0 | 41 / 40 |
| Connected quotient | `15200453981899850199/8000159200000000000` | 5.267962 | 6964768 | 51 / 0 | 64 / 63 |
| Disconnected original | `1/100000000` | 0.000176 | 696 | 0 / 1 | 1 / 27 |
| Disconnected quotient | `7600000077/2500000000` | 0.136023 | 521348 | 3 / 0 | 33 / 32 |

The complementary quotient representative reduces the connected
witness from 150 group constants in the first implementation to 51.
The isolated-generator lower bound avoids all original-query cut
and signed-search allocations in the disconnected example.

| Query / cut | Vertices | Positive edges | Phase and contraction additions | Comparisons | Maximum capacity / scale bits |
|---|---:|---:|---:|---:|---:|
| Connected original | 202 | 2729 | 1393801 | 1373901 | 93 / 40 |
| Connected quotient | 201 | 20100 | 1373300 | 1353599 | 117 / 63 |
| Disconnected original | 0 | 0 | 0 | 0 | none |
| Disconnected quotient, perturbed region | 51 | 1275 | 23325 | 22149 | 108 / 55 |
| Disconnected quotient, odd support bound | 4 | 6 | 13 | 12 | 86 / 33 |

In the last query the exact odd-component search visited 13 nodes,
pruned six, and evaluated 15 settled edge terms. Other bipartite
regions used the uniform complete formula. Counts omit matrix
initialization, capacity scaling/LCM, group traversal and bit-operation
costs; the time and memory measurements include those operations
inside the timed query. The norm and primitivity checks follow the
timed interval.

The untraced overlapping path queries used the same exact input
and agreed with the independent reference in all six cases:

| Groups | Rank | Pair features | Projected | Cut seconds | Enumeration seconds | Enumerated subsets | Boundary tests | Cut additions / comparisons |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| 6 | 6000015 | 5000025000040 | no | 0.000167 | 0.000626 | 63 | 315 | 71 / 61 |
| 6 | 6000015 | 5000025000040 | yes | 0.000163 | 0.000615 | 62 | 310 | 45 / 39 |
| 10 | 10000045 | 9000081000240 | no | 0.000273 | 0.014157 | 1023 | 9207 | 265 / 229 |
| 10 | 10000045 | 9000081000240 | yes | 0.000352 | 0.014368 | 1022 | 9198 | 201 / 173 |
| 14 | 14000091 | 13000169000728 | no | 0.000454 | 0.301042 | 16383 | 212979 | 651 / 573 |
| 14 | 14000091 | 13000169000728 | yes | 0.000658 | 0.303766 | 16382 | 212966 | 533 / 467 |

The timings show an improvement on these specific paths; the
reference's exponential subset count versus the cut solver's cubic
group-level operation bound explains the scaling difference. These
are not measurements of optimal description length or a comparison
against dense expanded Gram methods. In particular we do not claim
that every instance is faster or that nonbipartite optimization
has the same complexity.

## 10. Verification and limits

Independent small tests explicitly construct the pair-feature Gram,
use exhaustive ternary vectors, compare rational group cuts against
all subsets, and check projected Gram entries and determinant by
an explicit Schur complement. Negative controls cover frustration,
signed cancellation, reverse and repeated directed blocks,
subtraction, conflicting namespaces, nonprimitive witnesses,
quotient cross terms, isolated blocks and zero-dimensional quotients.
The old LXXXI tests remain in place. The independent enumeration
and small explicit matrices are references only; production never
visits the expanded generators.

The Lean additions in `SymbolicGroupLattice.lean` prove the integer
equal/opposite-sign magnitude-level inequalities, signed block
count identity, Cartesian size-product factorization and
denominator-cleared projected capacity and representative-shift
identities. The anchor sum is the row-product specialization.
The sign-case count interpretation, full finite-level theorem,
group triangle rounding, Stoer-Wagner correctness, primitive
integral quotient geometry and Python execution are mathematical
arguments or tests, not fully formalized Lean theorems.
No new dependencies, admitted statements or paper translation are introduced.

**Python example source:** [`symbolic_group_examples.py`](../src/lattice_filtration_equations/symbolic_group_examples.py)
