# LXXX. Category equations as lazy lattice constructors

This is a library application, not a new general
lattice reduction algorithm. It extends [XIII](graph-relations.md) and
the local metric infrastructure of [LXXIX](optimized-lattice-e.md).

## 1. A category equation is the input, not an output of a Gram calculation

```pycon
>>> from fractions import Fraction
>>> from category_equations import from_operator
>>> from lattice_filtration_equations import lazy_lattice, lazy_pair_lattice
>>> I, O, C = from_operator(lambda a, b: None)
>>> E = C("a", "c")*C("X") + C("a", "d")*C("Y") + C("b", "c")*C("Z") + C("b", "d")*C("W")
>>> L = lazy_lattice(E, cardinalities=dict.fromkeys("XYZW", 3))
>>> v = L.bipartite_relation()
>>> v
{'a': 1, 'b': 1, 'c': -1, 'd': -1}
>>> L.cancels(v), L.norm_squared(v)
(True, Fraction(4, 1))
>>> Q = L.quotient(v)
>>> Q.entry("b", "b"), Q.entry("b", "c"), Q.entry("c", "d")
(Fraction(27, 4), Fraction(13, 4), Fraction(-1, 4))
>>> L.entry("c", "d")
Fraction(0, 1)
>>> Q.coordinates(v)
{'b': Fraction(0, 1), 'c': Fraction(0, 1), 'd': Fraction(0, 1)}

```

These are the Chapter XIII metric and primitive signed line for
$m=3,r=1$. The last two queries show that the quotient is not obtained
by retaining the original Gram sparsity.

## 2. Semantics and cost

Each distinct destination label $D$ in the stored ordinary category
graph denotes a disjoint block of $m_D$ formal destinations, of
uniform positive rational weight $\mu_D$. The incoming generator
set is $S_D$. A coefficient vector is a mapping with missing entries
zero. Exact integer or `Fraction` coefficients are accepted, with
integers representing lattice points. The default regularizer is 1.

```math
B_E(x,y)=r\sum_a x_a y_a+\sum_D m_D\mu_D
\left(\sum_{a\in S_D}x_a\right)\left(\sum_{a\in S_D}y_a\right).
```

This defines a positive definite metric for positive $r$. It equals
the regularized weighted incidence Gram form, by grouping equal
columns, but no incidence or Gram matrix is constructed. Category
addition remains set union. Two terms with the same destination
label merge their incoming supports; they do not add another
destination block. Distinct labels denote disjoint blocks by contract.
Partially overlapping blocks must be partitioned before constructing
the term. The ordinary graph itself still has only one vertex per
group label: it is not contextually equal to its expansion. Neither
exposed interfaces nor connector callbacks are metric operations.

```pycon
>>> huge = lazy_lattice(E, cardinalities=dict.fromkeys("XYZW", 1000000))
>>> huge.logical_destinations, len(huge.groups), sum(len(g.support) for g in huge.groups)
(4000000, 4, 8)
>>> huge.norm_squared(v)
Fraction(4, 1)

```

With $n$ generators, $k$ groups, and $s$ stored memberships, the
input uses $O(n+k+s)$ objects plus the bit lengths of the metadata.
A bilinear query takes $O(n+s)$ arithmetic operations on dense
coefficient mappings (sparse mappings can be smaller). Multiplicities
cost logarithmic storage in their value, not one object per
destination. Category operations themselves may materialize their
stored edges, so this is not a lazy constructor for arbitrarily
large products of *generator* labels. Arithmetic bit costs are not
included in the operation bound.

Weighted incidence signatures or sparse factored linear forms can
achieve the same cost and can be shorter to write. The value here
is an executable interpretation of existing `C`, `+`, `*`, and `-` graph
operations, not a demonstrated advantage in optimal description length.

## 3. Cancellation, restriction and quotient

For positive weights, all incidence terms vanish on $v$ exactly when
every group sum is zero. Then $B_E(x,v)=r(x\cdot v)$ and
$B_E(v,v)=r(v\cdot v)$. The entire incidence part of the metric
descends to the quotient unchanged. Only the regularizer projects:

```math
B_Q(x,y)=B_E(x,y)-r\frac{(x\cdot v)(y\cdot v)}{v\cdot v}.
```

In general the subtracted term is instead
$B_E(x,v)B_E(v,y)/B_E(v,v)$. The API selects the special formula
only after exact cancellation checking. A coefficient $1$ or $-1$
allows an integral quotient chart by eliminating that coordinate,
so the line is primitive. Lines without a unit coefficient require
a general unimodular completion and are rejected by this API,
even if primitive. A projected metric can be quotiented again
in its own basis; the general rule applies, not the original
incidence-kernel shortcut. The coordinate quotient can also be
evaluated via the existing cached `ProjectedMetric` using `as_oracle()`.
Coordinate restriction intersects the incoming supports and
keeps the positive regularizer. General signed sublattices can
be evaluated by substituting their integral coefficient maps
into the pairing, but automatic basis completion is outside scope.

```pycon
>>> L.restrict(("a", "c")).entry("c", "c")
Fraction(7, 1)
>>> L.quotient({"a": 1}).entry("c", "d")
Fraction(-9, 7)
>>> perturbed = lazy_lattice(E + C("a")*C("U"), cardinalities=dict.fromkeys("XYZW", 3))
>>> perturbed.cancels(v), perturbed.norm_squared(v)
(False, Fraction(5, 1))
>>> perturbed.quotient(v).entry("b", "c")
Fraction(16, 5)
>>> L.pairing({"a": 1, "b": -1}, {"c": 1})
Fraction(0, 1)

```

A signed coefficient is not category subtraction. Overlapping
incidence can cancel; absence of shared support is sufficient
but not necessary for orthogonality.

## 4. A shorter pair-feature interpretation

```pycon
>>> P = lazy_pair_lattice(C("a", "b")*C("c", "d"), cardinality=3)
>>> P.bipartite_relation() == v
True
>>> P.quotient(v).entry("b", "c")
Fraction(13, 4)

```

In this different interpretation each stored directed edge denotes
a distinct destination block whose incoming support is the pair of
endpoints. Both endpoints are generators. This is not contextual
equality with `E`. A weighted complete bipartite graph is an equally
valid conventional shorthand.

When every incoming support has size two and the undirected pair
graph is connected and bipartite, choosing opposite signs on its
two sides determines the entire integral incidence kernel. The
line has squared length $nr$. Changing the signs of one side
turns the feature sums into differences and the kernel into the
constant line. The projected metric on integer vertex values
modulo constants is

```math
Q(y)=\sum_{ij\in H}w_{ij}(y_i-y_j)^2+
\frac{r}{n}\sum_{i\lt j}(y_i-y_j)^2.
```

Parallel feature weights add. For any nonempty proper subset $S$
the indicator vector has energy equal to the cut weight plus
$r|S|(n-|S|)/n$. Conversely, subtract the minimum value from a
nonconstant integer vector and take its nonempty level sets.
For integers $d$, $d^2\ge |d|$; absolute differences count level
sets separating the endpoints. Hence the vector energy is at least
the sum of the energies of its level-set indicators, and at least
the minimum cut energy. This proves

```math
\lambda_1(Q)^2=\min_{\varnothing\ne S\subsetneq V}
\left(w(\partial S)+\frac{r}{n}|S|(n-|S|)\right).
```

For the four-cycle example with uniform weight $m$, each nonconstant
integer vector crosses at least two cycle edges and has at least
three unequal pairs. A singleton indicator attains both bounds.
In the original lattice every noncancelling integer vector has
at least $2m$ incidence energy and at least $r$ regularizer energy.
A coordinate generator attains this bound. Therefore

```math
\lambda_1(L)^2=\min(4r,2m+r),\qquad
\lambda_1(Q)^2=2m+3r/4.
```

This proof is structural and does not enumerate lattice points.
The library discovers the bipartite relation, not a general
minimum cut or shortest-vector solution. The complete-graph
penalty can be written implicitly, but an efficient general
minimum-cut implementation exploiting that representation is
not claimed.

## 5. Paper usage and verification

[XXXII, Lemma 10.5](degree-laws-translation.md) uses the same
constructor for a noncancelling primitive kernel and its quotient.
The typed image map and degree proof are separate from the graph
interpretation. No ML-KEM algorithm, cryptographic attack or
general module-lattice metric constructor is claimed.

Run:

```bash
python -m lattice_filtration_equations.lazy_lattice_examples
python -m unittest discover -s tests -p test_lazy_lattice.py -v
python -m doctest -v doc/lazy-lattice.md
```

The tests use the explicit small Chapter XIII category graph as a
control, compare the two interpretations on all generator pairings,
check a million-size block, and test shared-label union, signed
cancellation, weighted and rational data, nonunit pivot rejection,
perturbation, restriction, and successive quotient cross terms.
No dense ambient matrix is needed by these new tests.

**Python example source:** [`lazy_lattice_examples.py`](../src/lattice_filtration_equations/lazy_lattice_examples.py)
