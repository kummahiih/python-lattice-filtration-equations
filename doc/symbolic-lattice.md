# LXXXI. Lazy category products and implicitly constructed high-rank lattices

Start with the original category product:

    >>> from category_equations import from_operator
    >>> from lattice_filtration_equations.symbolic_lattice import GeneratorGroup, SymbolicLattice
    >>> I, O, C = from_operator(lambda a,b: None)
    >>> A, B = GeneratorGroup("A", 2), GeneratorGroup("B", 3)
    >>> L = SymbolicLattice(C(A)*C(B), weight=2)
    >>> L.rank, L.logical_features
    (5, 6)
    >>> L.entry(A.at(0), B.at(2))
    Fraction(2, 1)
    >>> L.shortest_squared(), L.quotient().shortest_squared()
    (Fraction(5, 1), Fraction(24, 5))

The product defines a lattice with five basis generators and six pair
features. No generator list, incidence matrix, or full Gram matrix
is built. The same expression works at any positive group sizes.

## 1. Interpretation

A GeneratorGroup is a typed symbolic label, with a unique string
namespace and positive integer size. Its formal members are indexed
from zero up to size minus one. Distinct namespaces are disjoint by
definition. Repeated occurrences of the same namespace and size name
the same group; conflicting sizes and products within one namespace
are rejected. Partially overlapping intended groups require partition
into disjoint atoms first; if that leaves a within-atom edge, this
pair constructor still rejects it. Ordinary labels are not accepted here.

The original C, +, *, and - still act on ordinary category objects
whose labels happen to be GeneratorGroup instances. Each frozen
directed block edge expands mathematically to one pair feature of
weight $m\gt0$ per ordered member pair. Addition is set union, not
addition of weights; opposite directed edges are distinct and their
weights add in the metric. Subtraction discards block edges according
to upstream semantics. Explicit groups can retain isolated generators.
Ports and callback execution do not enter the metric. This is the pair
interpretation of [LXXX](lazy-lattice.md), not a change to the algebra.
Contextual graph equality, typed-map equality, integral isometry, and
equality of numerical invariants are separate claims.

For two groups of sizes $p,q$, put $n=p+q$ and regularizer $r\gt0$.
Let $s_A(x)$ and $s_B(x)$ be the coefficient sums in each group.
Expansion of each pair feature once gives

$$
B(x,y)=(r+qm)x_A\cdot y_A+(r+pm)x_B\cdot y_B+
m(s_A(x)s_B(y)+s_B(x)s_A(y)).
$$

This is equivalent to the block matrix

$$
G=\begin{pmatrix}
(r+qm)I_p&mJ_{p,q}\cr
mJ_{q,p}&(r+pm)I_q
\end{pmatrix}.
$$

The feature contribution on a vector is the sum of $m(x_i+x_j)^2$
over the formal pairs. Positivity of $r$ proves positive definiteness
and rank $n$. Sparse inner products need only coordinate intersections
and group sums. In particular two distinct generators of the same
group are orthogonal; a zero-sum difference within one group is
orthogonal to every generator outside that group.

## 2. Kernel, determinant and quotient

The feature kernel is exactly the line of constant values on each
side with opposite signs: the equation $x_i+x_j=0$ on every pair
forces this. Its primitive integer generator $v$ is represented by
the two group signs. It has $Gv=rv$ and squared length $nr$; it is
not the kernel of the positive definite Gram matrix.

Within each group the real zero-sum space is invariant and has
eigenvalue $r+qm$ or $r+pm$, with multiplicity $p-1$ or $q-1$.
On constant values the operator is

$$
T=\begin{pmatrix}r+qm&qm\cr pm&r+pm\end{pmatrix}.
$$

Its determinant is $(r+qm)(r+pm)-pq m^2=r(r+nm)$.
Multiplying the invariant-space determinants gives

$$
\det G=r(r+qm)^{p-1}(r+pm)^{q-1}(r+nm).
$$

The unit coefficient of $v$ permits replacing a coordinate basis
vector by $v$ with determinant of absolute value one. Thus the
line is saturated and the remaining coordinates give an integral
quotient chart. Orthogonal projection gives

$$
B_Q(x,y)=B(x,y)-\frac{r}{n}(x\cdot v)(y\cdot v),
\qquad \det G_Q=\frac{\det G}{nr}.
$$

The latter is the Schur determinant formula in the unimodular
chart, not the product of nonzero eigenvalues of the projected
ambient matrix. The quotient accepts sparse representatives,
including the pivot; it does not enumerate its chart or emit a
potentially dense coordinate map. For distinct coordinates on the
same side, the projected pairing is $-r/n$, not zero.

    >>> L.quotient().entry(A.at(0), A.at(1))
    Fraction(-1, 5)
    >>> L.bipartite_determinant().expand() == L.determinant().expand()
    True
    >>> L.quotient().determinant().expand() == L.determinant().expand()/5
    True

## 3. Exact minima, including singleton sides

Change signs on the second side. Pair sums become differences
and $v$ becomes the constant line. Every nonconstant integral
vector has a nonempty proper level set. For a cut with $a$ vertices
on the first side and $b$ on the second, its edge count is

$$
a(q-b)+(p-a)b.
$$

Assume $p\le q$ by symmetry. If $a=0$ or $a=p$, a nontrivial
cut has at least $p$ edges. If $0\lt a\lt p$, the expression is affine
in $b$ and its minimum on $0\le b\le q$ is at least $q$.
The bound $p$ is attained by a singleton on the second side.
This includes $p=1$ and $p=q=1$. Integer differences across a
level-set cut have squared magnitude at least one, so every
noncancelling integer vector has incidence energy at least $mp$.
The regularizer contributes at least $r$, and a singleton of
minimum degree attains both. A nonzero kernel multiple has norm
at least $nr$, attained by $v$. Consequently

$$
\lambda_1(L)^2=\min(nr,r+m\min(p,q)).
$$

In the projected quotient the regularizer equals
$r/n$ times the sum of squared differences over all unordered
pairs. Any nonconstant integral vector has at least $n-1$
unequal pairs: a nonempty proper level set of size $t$ separates
$t(n-t)\ge n-1$ pairs. A singleton of minimum degree attains
both bounds simultaneously, hence

$$
\lambda_1(Q)^2=m\min(p,q)+\frac{r(n-1)}{n}.
$$

These arguments prove global minima, including rational positive
weights and regularizers, without a bounded shortest-vector search.

## 4. More than two symbolic groups

    >>> D = GeneratorGroup("D", 4)
    >>> P = SymbolicLattice(C(A)*C(B)+C(B)*C(D))
    >>> P.complete_bipartite()
    (6, 3, Fraction(1, 1))
    >>> E = GeneratorGroup("E", 5)
    >>> T = SymbolicLattice(C(A,B)*C(D,E))
    >>> T.complete_bipartite()
    (5, 9, Fraction(1, 1))

The first expression describes the same metric up to permutation
as a complete bipartite graph with sides $A\cup D$ and $B$;
the second directly constructs all four block connections. The
first is not a contextual category equality with a reversed edge:

    >>> C(A)*C(B)+C(B)*C(D) == C(A,D)*C(B)
    False
    >>> P.determinant().expand() == SymbolicLattice(C(A,D)*C(B)).determinant().expand()
    True

The second check alone would establish only determinant equality;
the full coordinate pair formula establishes the stronger integral
isometry (the identity on the same formal basis). No typed-map
equality follows. Recognition checks all group-level neighbors and combined weights.
It replaces the separate tasks of building pairs, discovering the
kernel signs, and choosing a family-specific determinant and minima
formula. A weighted bipartite blow-up graph provides the same shortcut.

Generally let $n_g$ be group sizes, $w_{gh}$ the total weight of
directed blocks between groups, and $d_g=r+\sum_h n_h w_{gh}$.
Each within-group zero-sum space has eigenvalue $d_g$. On constant
values the operator has diagonal $d_g$ and off-diagonal $n_h w_{gh}$.
Its indicator-basis Gram has entries multiplied by $n_g$ in row $g$.
Thus for the small constant-value operator $T$,

$$
\det G=\det T\prod_g d_g^{n_g-1}.
$$

Only the group-level matrix is needed for determinant evaluation.
For a connected bipartite block graph the signed kernel and
projected quotient rules above remain valid. Uniform complete
bipartite recognition is required for the fast minima formula;
a missing block or unequal combined weights is not silently treated
as that family. The next section supplies a different exact rule.

The real orthogonal decomposition is not an integral direct sum.
In each group, the integral zero-sum lattice plus the integer
constant line has index $n_g$: the coordinate-sum map modulo $n_g$
has precisely this kernel. The full index is the product of group
sizes. Each zero-sum lattice is saturated, but their direct sum
with the constant lattice need not be. Projection to group constants
allows fractional means, not just integer means. The determinant
uses the operator, not the determinant of an unsaturated basis.

A coordinate restriction retains the old diagonal, including
features incident to omitted generators. Removing graph connections
instead changes the diagonal. These are different operations.

    >>> i = L.groups[0].at(0)
    >>> L.restrict([i]).entry(i,i)
    Fraction(7, 1)
    >>> X = SymbolicLattice(C(A,B)*C(D,E)-C(A)*C(E))
    >>> X.entry(A.at(0), E.at(0))
    Fraction(0, 1)

Restriction stores just the selected finite chart, not the original
rank. Arbitrary huge non-prefix subsets are not compressed by this
method; use the underlying sparse pairing for a few queried coordinates.

## 5. A group-cut rule beyond complete bipartite geometry

The same category construction gives an exact reduction for every
connected bipartite blow-up, including unequal positive rational weights.
After the sign change, consider any nonempty subset of vertices.
The original indicator energy is cut weight plus $r|S|$, and for
the quotient it is cut weight plus $r|S|(n-|S|)/n$ (exclude the full set).
For the original norm, positive and negative integral level sets
decompose absolute differences across edges and absolute values at
vertices. Since $d^2\ge |d|$ for integral $d$, every nonzero vector
has energy at least the sum of its nonempty level-set indicator
energies. For the quotient the same argument applies after subtracting
the minimum coordinate, using the all-pairs regularizer of LXXX.
Thus each minimum is attained by an indicator.

Let $a_g$ count selected vertices in group $g$, and $t=\sum_g a_g$.
The cut weight is

$
\sum_{g\lt h}w_{gh}\bigl(a_g(n_h-a_h)+(n_g-a_g)a_h\bigr).
$

For fixed other counts this expression is affine in $a_g$.
Adding either regularizer penalty makes it separately concave
(the original penalty is affine). For the projected penalty, after
multiplication by $n$, the dependence on one group count is a
quadratic $f(a)=c+ba-ra^2$. For any interval with endpoints
zero and $h$,

$
hf(a)-(h-a)f(0)-af(h)=rha(h-a)\ge0
$

for $0\le a\le h$. Translation gives the same statement on
an interval with nonzero lower endpoint. This is the exact
denominator-cleared chord identity checked in Lean. On the allowed integer interval
the minimum occurs at an endpoint. If two groups are partially
selected, one can be pushed to zero or its full size while leaving
the subset nonempty and proper. Repeat until at most one group
is partial. If the other groups include both full and empty groups,
push the last partial group to an endpoint too. Otherwise the only
additional endpoint is a singleton or its complement, imposed by
nonemptiness or properness. The complement has the same quotient
energy and no smaller original energy than the singleton.
The original full set is also allowed.

**Group-cut theorem:** it suffices to compare singletons (use
minimum weighted degree), unions of entire groups, and the original
full set. This reduces the exact minimum to a calculation with
the group-level weights $n_g n_h w_{gh}$; no vertex pairs are
materialized. The implementation uses bounded enumeration of group
subsets, exponential only in the number of groups. It is not a
general fast minimum-cut algorithm. A conventional weighted cut
solver on this reduced graph could replace that enumeration.

    >>> from fractions import Fraction as F
    >>> A,B,D,E = (GeneratorGroup(name,2) for name in "ABDE")
    >>> W = SymbolicLattice(C(A)*C(B)+C(B)*C(D)+C(D)*C(E), weights={(A,B):10,(B,D):F(1,10),(D,E):10})
    >>> W.cut_shortest_squared(), W.quotient().cut_shortest_squared()
    (Fraction(22, 5), Fraction(12, 5))

Here the union of two groups across a weak bridge beats any singleton.
The API refuses this example in the uniform complete bipartite
shortcut, but accepts it under the group-cut theorem. Odd cycles
and disconnected graphs are outside the implemented signed-line
and group-cut scope.

## 6. Competing descriptions and actual costs

The million-by-million example stores two group records, one
directed edge record, two diagonal entries and two neighbor entries.

    >>> A, B = GeneratorGroup("A", 10**6), GeneratorGroup("B", 10**6)
    >>> H = SymbolicLattice(C(A)*C(B))
    >>> H.rank, H.logical_features
    (2000000, 1000000000000)
    >>> H.storage_counts["materialized_generators"], H.storage_counts["materialized_pair_features"]
    (0, 0)
    >>> H.quotient().line.support_size
    2000000
    >>> H.norm_squared(H.signed_line())
    Fraction(2000000, 1)
    >>> H.quotient().norm_squared(H.signed_line())
    Fraction(0, 1)
    >>> len(H.bipartite_determinant().factors)
    4

The determinant factors are rational bases and integer exponents;
calling expand is deliberate and can require enormous memory.
For $k$ groups and $e$ directed block edges the storage bound is
$O(k+e)$ records plus names and exact-number bit lengths. Pairing
uses $O(s+t+e)$ arithmetic operations for sparse support sizes
$s,t$; a two-singleton query above processes two coefficients and
one block, not a trillion features. The constant determinant
requires $O(k^2)$ rational entries and $O(k^3)$ arithmetic
operations. These are operation bounds, not timing or byte counts.
For a sparse pairing with $s,t$ nonzero coefficients, the actual loop
executes $s+t$ group-sum additions, $s$ diagonal multiply-multiply-add
steps and $e$ block multiply-multiply-add-multiply-add steps: at most
$4s+t+5e$ rational arithmetic operations, excluding validation and
zero filtering. For two singleton inputs and one block this is ten.
The executable example separately reports traced Python allocation
bytes (current and peak) for construction and queries, starting after
imports; this is not total process RSS or a universal memory bound.
The [verified implementation CI run](https://github.com/kummahiih/python-lattice-filtration-equations/actions/runs/47375999867)
reported 53730 current / 54494 peak bytes on Python 3.10 and
12653 current / 16775 peak bytes on Python 3.12. This measures the
specified construction and queries on those runners only.
Exact integer bit costs depend on the input. No measured general
speedup is asserted.

For a fixed label convention, the ASCII expression
C(A,B)*C(D,E) is 13 characters; the four separate products joined
by plus signs are 39 characters without whitespace. These are
literal source character counts, not a mathematical compression
score. The conventional bipartite blow-up description is equally
short in its own notation. The category expression replaces the
explicit edge specification in the implementation; it does not
replace the metric identity or its proof.

Symbolic block matrices are particularly convenient for the
two-block determinant. Signed weighted graph Laplacians give the
cut argument directly. Factored bilinear forms give the same sparse
query cost; a lazy Gram oracle alone does not provide the global
determinant or minima. Equitable partitions give exactly the small
constant-value operator. Category products, union and discard are
useful construction syntax, especially when reused across queries;
the geometric reduction is conventional mathematics. Neither
identity/termination boundary operations nor a typed-map
certificate are needed to derive this metric. No universal
compression advantage or general lattice reduction is established.

## 7. Verification and limits

The independent tests materialize small incidence Gram matrices
and project them directly using exact SymPy arithmetic. They check
all entries, determinants and bounded norm controls, rational
parameters, singleton groups, duplicate and reverse edges,
perturbations, disconnected and overlapping-namespace rejection.
The bounded controls supplement the proofs, not replace them.
The group-cut theorem is tested independently by all indicator
energies on the eight-generator bridge example.
General partial overlaps, within-group edges, nonuniform
individual bridges (split groups first), disconnected kernel
quotients and repeated arbitrary projections are outside this API.

Run:

    python -m unittest discover -s tests -p test_symbolic_lattice.py -v
    python -m doctest -v doc/symbolic-lattice.md

The Lean slice proves the integer constant-operator determinant
identity and the denominator-cleared chord identity and nonnegativity.
The spectral decomposition, integral saturation, rational specialization,
level-set decomposition, endpoint reduction and Python correspondence
are mathematical arguments here, not claimed Lean theorems.
