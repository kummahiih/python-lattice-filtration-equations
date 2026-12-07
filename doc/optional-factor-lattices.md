# CXL — Optional-factor products and their lattice invariants

Can products of the form (A+I)(B+I)... reveal mathematical
structure beyond a shorter expression? This exploratory chapter
uses actual category operations, exact Gram matrices and the
existing canonical filtration solver. The factors are initially
singleton terms; arbitrary subgraphs are not treated as single
letters without further hypotheses.

## 1. Order and multiplicity

Fix a connector and an ordinary finite label frame. Write
$F_a=C(a)+I$. For a word $w=a_1\cdots a_n$, define

```math
P(w)=F_{a_1}F_{a_2}\cdots F_{a_n}.
```

Use the ordinary balanced unit C(I) for the empty product,
not literal I. The [balanced multiplication rule](categorical-foundations.md)
implies by induction that both ordinary interfaces are the set
$S$ of letters appearing in the word, both contain the identity
pass-through, and the stored edge set is

```math
E(w)=\lbrace(a_i,a_j):1\le i\lt j\le n\rbrace.
```

The induction appends one factor: the previous interface S gains
the new letter and every old letter gains an edge to it. This
is an instance of the existing balanced monoid model, not an
assumption that unrestricted multiplication is associative.
All computations below construct genuine upstream terms.

```pycon
>>> from lattice_filtration_equations.optional_factor_examples import *
>>> f = Frame(tuple("abc"))
>>> p = optional_product(f, "abc")
>>> context_equal(p, (f.C("a")+f.I)*(f.C("b")+f.I)*(f.C("c")+f.I))
True
>>> sorted(f.state(p).edges)
[('a', 'b'), ('a', 'c'), ('b', 'c')]
>>> context_equal(p, optional_product(f, "cba"))
False
>>> context_equal(optional_product(f, "aa"), optional_product(f, "aaa"))
True
>>> sorted(f.state(optional_product(f, "aa")).edges)
[('a', 'a')]

```

Distinct letters encode their total order. A self-edge records
whether a letter occurs at least twice, not its exact count.
Pairs of different letters record whether an occurrence of one
precedes an occurrence of the other (not necessarily immediately).
Consequently equality of these products is precisely equality of
the sets of scattered subwords of lengths one and two. This
is [Simon's congruence at level two](https://doi.org/10.4230/LIPIcs.MFCS.2018.62).
The literature studies this relation and shortest representatives
for general subword lengths; see also
[Efficiently Testing Simon's Congruence](https://doi.org/10.4230/LIPIcs.STACS.2021.34).
Here the connection is to the existing category API and its
lattice metrics, not a new result about Simon's congruence.

## 2. A shortest factorization certificate

Retain the first and last occurrence of each letter (only once
for a singleton). Every edge $(a,b)$ in the original word is
witnessed by the first occurrence of a preceding the last
occurrence of b. This includes loops. The reduced word therefore
has exactly the same interfaces and edges.

Each letter in S must occur at least once, and each letter with
a loop at least twice. Thus the reduction reaches the exact
lower bound on singleton factor count:

```math
\mathrm{minlength}(P)=|S|+|\lbrace a\in S:(a,a)\in E\rbrace|.
```

This is a multiplicity invariant of the product. It is not
necessarily a unique factorization.

```pycon
>>> "".join(minimal_factors(f, "ababa"))
'abba'
>>> context_equal(optional_product(f, "abab"), optional_product(f, "baba"))
True
>>> context_equal(optional_product(f, "aabb"), optional_product(f, "abab"))
False
>>> context_equal(optional_product(f, "ab"), optional_product(f, "aba"))
False

```

All nonempty words saturate after squaring: P squared has
every possible edge between the letters of S, because one
copy of the word precedes the next copy. Further powers add
nothing. This is a restricted analogue of repeated roots,
not ordinary polynomial multiplicity.

```pycon
>>> context_equal(p*p, p*p*p)
True
>>> len(f.state(p*p).edges)
9
>>> exhaustive_check()
(364, 133)

```

The finite control enumerates the empty word and all words of
length at most five over three letters. It compares actual
upstream terms with the independent subsequence model, checks
the shortest representative length against enumeration and
checks square stability for each term. The general identities
follow from the balanced state formula and the endpoint argument,
not the finite count. No new Lean theorem is claimed.

## 3. Same spectral polynomial, different lattice filtration

Take a fixed two-letter frame (a,b), retaining even labels with
no outgoing edges, so all products give metrics on the same
integer coefficient group. If M is the binary adjacency matrix,
use the existing framed incidence metric

```math
G_\lambda=MM^T+\lambda I,\qquad \lambda\gt 0.
```

Here the matrix identity I is not the literal category I. The
positive regularizer makes the metric positive definite.
The determinant polynomial can be computed without inventing
any multiplication or addition of category coefficients.

```pycon
>>> f2 = Frame(tuple("ab"))
>>> gram(f2, "ab")
((2, 0), (0, 1))
>>> gram(f2, "aab")
((3, 0), (0, 1))
>>> gram(f2, "abb")
((2, 1), (1, 2))
>>> from sympy import symbols
>>> z = symbols("z")
>>> determinant_polynomial(f2, "aab", z)
z**2 + 2*z
>>> determinant_polynomial(f2, "abb", z)
z**2 + 2*z
>>> Matrix(gram(f2, "aab")).eigenvals() == Matrix(gram(f2, "abb")).eigenvals()
True

```

Both Gram matrices have eigenvalues 1 and 3, hence squared
covolume 3. But the first has a lattice vector of squared
length 1, whereas the second has minimum squared length 2.
For the second, the norm form is twice the positive integer
form $u^2+uv+v^2$. Therefore the lattices are not integrally
isometric despite the same eigenvalues.

```pycon
>>> [s.rank for s in canonical_filtration(gram(f2, "aab"))]
[0, 1, 2]
>>> [s.rank for s in canonical_filtration(gram(f2, "abb"))]
[0, 2]

```

The first product has a destabilizing line; the second is
semistable. Repeating the first factor versus the last changes
the lattice's canonical filtration. This is an exact property
of the factor order and multiplicity, not a cost improvement.
It also shows why the determinant polynomial alone cannot be
a complete invariant for these equations.

As a larger simple control, distinct factors give a strictly
upper triangular adjacency matrix in factor order. On a
fixed frame the final row is zero and contributes one extra
factor of the regularizer to the determinant polynomial,
relative to the outgoing-row-only embedding.

```pycon
>>> determinant_polynomial(f, "abc", z)
z**3 + 3*z**2 + z
>>> determinant_polynomial(f, "abc", z) == determinant_polynomial(f, "cba", z)
True

```

Reversing the word transposes its adjacency matrix, preserving
its singular values. This spectral invariant does not imply
contextual equality or an integral lattice isometry.

## 4. Rotation and shear: equality versus rank loss

Use actual coordinate labels and the rotation operator t.
The Euclidean coordinate Gram is a separate interpretation
from the framed incidence metric in Section 3.

```pycon
>>> term, g = rotation_case(0, pi/3)
>>> g.det()
3/4
>>> term, g = rotation_case(0, pi)
>>> len(generator_vectors(term)), g.det()
(2, 0)
>>> term, g = rotation_case(0, 0)
>>> len(generator_vectors(term)), g.det()
(1, 1)

```

For two unit vectors with relative angle theta, the determinant
of the two-occurrence Gram is $\sin^2(\theta)$. At opposite
directions they are distinct dependent labels; at equal angles
the API deduplicates the identical coordinate labels, so the
actual distinct-label Gram is one-by-one and nonzero. A root
of the occurrence determinant must not be confused with the
determinant of the deduplicated coordinate Gram.

Shear the two standard basis vectors independently to $(1,x)$
and $(y,1)$. Their occurrence basis determinant is $1-xy$,
so the squared area is $(1-xy)^2$. The existing geometry
API can take these exact transformed columns directly, as in
[arithmetic deformation](arithmetic-deformation.md); we do
not invent a general shear operator.

```pycon
>>> x, y = symbols("x y", real=True)
>>> term, g = shear_case(x, y)
>>> g.det().expand() == ((1-x*y)**2).expand()
True
>>> term, g = shear_case(2, Rational(1, 2))
>>> len(generator_vectors(term)), g.det()
(2, 0)
>>> term, g = shear_case(1, 1)
>>> len(generator_vectors(term)), g.det()
(1, 2)

```

The first specialization lies on the polynomial zero set
but has two distinct dependent vectors. The second merges
the labels. The actual independent-generator lattice API
rejects dependent distinct generators; the underlying
integer span may or may not be discrete. No inference of
a full-rank lattice or a canonical filtration at a singular
parameter is made.

For noncolliding singleton labels the product retains their
directed order, so swapping the factors changes the term even
if the coordinate Gram stays isometric. For coincident
labels, swapping them makes no difference. More generally
one should distinguish factor equality, coordinate collision,
rank loss, integral isometry, spectral equality and slope
walls. A single scalar polynomial cannot detect all six.

## 5. Simon congruence in linear time from two degree scans

The first occurrence of a letter a and the last occurrence of b
determine whether the edge a to b exists: the former must
strictly precede the latter. Consequently all outgoing
neighborhoods are nested in decreasing order of first
occurrence, and incoming neighborhoods are nested in increasing
order of last occurrence. The binary adjacency, with separate
row and column orderings, is a Ferrers (chain) graph.

Write $d_a$ for outgoing degree and $c_a$ for incoming degree.
These two integers per named letter completely determine the
contextual state of a singleton optional product. To see this,
sort the rows by decreasing outgoing degree. Every column has
its ones in an initial segment of this order, of length its
incoming degree; ties in row degree correspond to identical
rows and cannot be split by a column. Thus equality of both
named degree dictionaries is equivalent to level-two Simon
congruence, including the observed support.

The outgoing degree is the number of distinct letters after
the first occurrence of a; the incoming degree is the number
of distinct letters before the last occurrence. A backward
scan and a forward scan, each maintaining a set of seen letters,
suffice. This avoids constructing the potentially quadratic
edge set. For a word of length n with m observed letters,
the two scans and equality of signatures cost expected O(n)
time under constant-cost hashing, with O(m) dictionary/set
space plus the O(n) materialized input tuple in this example.
The algorithm does not construct an expanded upstream term
until an independent verification is requested.

```pycon
>>> degree_signature("aab")
{'a': (2, 1), 'b': (0, 1)}
>>> degree_signature("abb")
{'a': (1, 0), 'b': (1, 2)}
>>> degree_equal("abab", "baba")
True
>>> degree_equal("aab", "abb")
False
>>> degree_root_check()
(364, 133)

```

The last control verifies the compressed signature in both
directions against the actual category API on all 364 words,
and checks the norm identity below against the actual fixed-frame
Gram matrices. It is an executable finite control, not a proof
of the general running time or a performance benchmark.

For general k, see Gawrychowski et al.,
[Efficiently Testing Simon's Congruence](https://doi.org/10.4230/LIPIcs.STACS.2021.34)
(2021), whose Simon-tree algorithm achieves linear time under
the stated alphabet assumptions. Compare Ukkonen's
[On-line construction of suffix trees](https://doi.org/10.1007/BF01206331)
(1995): suffix trees represent contiguous substrings, whereas
Simon's congruence compares scattered subsequences.
[Simon's Congruence Pattern Matching](https://doi.org/10.4230/LIPIcs.ISAAC.2022.60)
(2022) studies congruent substrings of a text, including
shortest and longest matches. We do not claim a new general-k
string matching algorithm.

## 6. Genuine lattice roots from equal future neighborhoods

In the squared-norm-two convention, a root of an integral
Euclidean lattice is a vector of squared length two. See
[Polarization of lattices: Stable cold spots and spherical designs](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/polarization-of-lattices-stable-cold-spots-and-spherical-designs/16B869EA8216480737BB2BD00B115F9D)
for root lattices and their standard types. This meaning
of root is not the same as a polynomial zero or a singleton
optional factor.

For the regularizer one, a difference of two coefficient unit
vectors has squared norm

```math
(e_a-e_b)^T G(e_a-e_b)
=2+|N(a)\mathbin{\triangle}N(b)|
=2+|d_a-d_b|.
```

The last equality uses the nested neighborhoods proved in
Section 5. Thus for distinct observed letters a,b the
difference is a root precisely when the degrees are equal.
A block of m equal outgoing degrees has the saturated
zero-sum lattice of integer vectors supported on that block.
On this lattice the incidence map vanishes and the metric
is just the ordinary coefficient dot product. The adjacent
differences form its standard $A_{m-1}$ root-lattice basis,
with Gram determinant m. Distinct blocks give orthogonal
difference-root lattices. This describes the difference roots,
not necessarily every squared-norm-two vector of the full
regularized metric.

```pycon
>>> difference_root_groups("abcabc")
{3: ('a', 'b', 'c')}
>>> difference_root_groups("abc")
{2: ('a',), 1: ('b',), 0: ('c',)}
>>> gram(f, "abcabc")
((4, 3, 3), (3, 4, 3), (3, 3, 4))

```

In the repeated cycle abcabc, every letter connects to
every letter. The lattice is not itself a root lattice of
type A2: it has rank three, with a proper rank-two A2
sublattice. The existing independent exact flag certifier
checks that the two difference roots give the canonical
first stage, and the remaining quotient has rank one.

```pycon
>>> flag = repeated_cycle_flag()
>>> flag.ranks
(0, 2, 3)
>>> Matrix(flag.quotients[0].gram).tolist()
[[2, -1], [-1, 2]]
>>> tuple(map(int, flag.cumulative_det_squared))
(1, 3, 10)
>>> flag.quotients[1].det_squared == Rational(10, 3)
True
>>> flag.verify(), flag.canonical
(True, True)

```

This is a bridge from an optional-factor word to a canonical
lattice stage: the repeated word produces indistinguishable
future neighborhoods, the differences produce genuine roots,
and the lattice certificate verifies the stage independently
of expression cost. It does not assert that every equal-degree
block of every word must be a canonical stage. More general
words and their projected quotients remain a research question.

Run the examples:

```bash
python -m lattice_filtration_equations.optional_factor_examples
python -m doctest -v doc/optional-factor-lattices.md
```

The scope is finite singleton products and the rank-two
examples, not general polynomial factorization, a general
canonical filtration algorithm or an extension of the
upstream category operations. No dependency is changed.
