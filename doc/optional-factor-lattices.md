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

Run the examples:

```bash
python -m lattice_filtration_equations.optional_factor_examples
python -m doctest -v doc/optional-factor-lattices.md
```

The scope is finite singleton products and the rank-two
examples, not general polynomial factorization, a general
canonical filtration algorithm or an extension of the
upstream category operations. No dependency is changed.
