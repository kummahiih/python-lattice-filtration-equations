# CXLI — Efficiently testing Simon’s congruence with the lattice API

[Previous chapter: CXL — Optional-factor products](optional-factor-lattices.md) · [Example index](examples/symbolic-lattice-geometry.md)

This chapter is a worked, level-two companion to Paweł Gawrychowski,
Maria Kosche, Tore Koß, Florin Manea and Stefan Siemer,
[**Efficiently Testing Simon’s Congruence**](https://doi.org/10.4230/LIPIcs.STACS.2021.34),
STACS 2021, LIPIcs 187, 34:1–34:18 ([arXiv](https://arxiv.org/abs/2005.01112)).
It also extends the geometric interpretation in the repository preprint
[Online lattice geometry of words](https://zenodo.org/records/24938394).

The STACS paper solves the general problem: for two distinct words, find
the largest k for which their sets of subsequences of length at most k
agree. It constructs Simon-trees on suffixes and a correspondence between
the trees in linear time under its alphabet assumptions. Equal words
have no finite maximum k. Our API does not implement that algorithm.
Instead it exposes the exact level-two relation, a linear-time compressed
test, and lattice invariants of the relation. The point of this chapter
is to show what the geometric and categorical interpretation adds,
not to claim a faster general string algorithm.

## 1. What does the test mean?

A scattered subsequence need not be contiguous. For example, ac is a
subsequence of abc, but ca is not. Write S_k(w) for the set of all
subsequences of w of length at most k, including the empty word.

`u ~_k v` means S_k(u) = S_k(v). At level one it means equal named
supports. At level two it also means equal ordered pairs, including
loops aa that witness a repeated letter.

| Words | Level one | Level two | Example distinction |
| --- | --- | --- | --- |
| abc, cba | yes | no | ab |
| ab, aba | yes | no | aa |
| abab, baba | yes | yes | aab at level three |
| aa, aaa | yes | yes | aaa at level three |
| empty word, a | no | no | a |

## 2. Actual category terms and exact equality

Use a common frame and the existing singleton optional-factor API.
For w = a1 ... an the product is

```math
P(w)=\prod_{i=1}^{n}(C(a_i)+I).
```

The ordinary balanced unit C(I) represents the empty product.
The state of P(w) contains the support S(w) in both ordinary
interfaces and the directed relation

```math
E(w)=\lbrace(a,b):\mathrm{first}_w(a)\lt\mathrm{last}_w(b)\rbrace.
```

The endpoints are only defined for observed letters. Under the
singleton balanced hypotheses of CXL, contextual equality of
P(u) and P(v) is exactly level-two Simon congruence.

```pycon
>>> from lattice_filtration_equations.optional_factor_examples import (
...     Frame, optional_product, context_equal, degree_signature, degree_equal,
...     gram, minimal_factors, ordered_degrees, min_gram_shortest,
...     min_gram_determinant, difference_root_groups, degree_root_check)
>>> f = Frame(tuple("ab"))
>>> context_equal(optional_product(f, "abab"), optional_product(f, "baba"))
True
>>> context_equal(optional_product(f, "ab"), optional_product(f, "aba"))
False
>>> sorted(f.state(optional_product(f, "aba")).edges)
[('a', 'a'), ('a', 'b'), ('b', 'a')]
>>> "".join(minimal_factors(f, "ababa"))
'abba'

```

Retaining the first and last occurrence of each letter preserves every
edge and is a shortest singleton factorization: each observed letter
must occur once and each loop requires a second occurrence. It is not
necessarily a unique representative. This is a concrete use of the
congruence as a certified rewrite of a restricted category product.

## 3. Testing without building the graph

For each named letter a let d(a) be its outgoing degree and c(a) its
incoming degree in E(w). The outgoing neighborhoods are nested in
first-occurrence order; the incoming neighborhoods are nested in
reverse last-occurrence order. Sorting rows by decreasing d makes
each column an initial segment of length c. Equal row degrees
correspond to identical rows, so no column can cut a tie block.

Consequently the dictionary a -> (d(a), c(a)) is a complete invariant,
including support. It is not merely a hash or a heuristic.

```pycon
>>> degree_signature("aab")
{'a': (2, 1), 'b': (0, 1)}
>>> degree_signature("abb")
{'a': (1, 0), 'b': (1, 2)}
>>> degree_equal("abab", "baba")
True
>>> degree_equal("aabb", "abab")
False
>>> degree_equal("", "")
True
>>> degree_equal("", "a")
False

```

The implementation uses a forward scan counting distinct letters before
the last occurrence, and a backward scan counting distinct letters after
the first occurrence. For lengths n and p this gives expected O(n+p)
time under constant-cost hashing, with O(m) dictionary/set space for
m distinct letters, plus the materialized input tuple in the existing
implementation. It avoids the potentially quadratic edge output. The
explicit category constructor is a semantic reference, not the fast path.

### A distinguishing subsequence of length at most two

When the signatures differ, a witness can be found from support or
the compressed degree data. The following reference helper uses the
first/last occurrences directly, avoiding edge materialization but
potentially examining quadratically many pairs. It is an explanatory
helper, not an existing API or a linear-time witness claim.

```python
def distinguishing_pair(u, v):
    def positions(w):
        first, last = {}, {}
        for i, a in enumerate(w):
            first.setdefault(a, i)
            last[a] = i
        return first, last

    fu, lu = positions(u)
    fv, lv = positions(v)
    difference = fu.keys() ^ fv.keys()
    if difference:
        return (next(iter(difference)),)
    for a in fu:
        for b in fu:
            if (fu[a] < lu[b]) != (fv[a] < lv[b]):
                return (a, b)
    return None

assert distinguishing_pair("ab", "aba") == ("a", "a")
assert distinguishing_pair("abab", "baba") is None
```

## 4. What the lattice adds — and what it forgets

On a common named frame let M be the binary adjacency matrix of E(w).
The incidence lattice has Gram matrix G = I + MM^T. Equivalently,
the rows of [I | M] are an explicit Euclidean basis.

The nesting gives

```math
G_{ab}=\delta_{ab}+\min(d(a),d(b)).
```

This geometry depends on the named outgoing degrees alone. It does
not retain all of the categorical relation.

```pycon
>>> gram(f, "abb")
((2, 1), (1, 2))
>>> gram(f, "baa")
((2, 1), (1, 2))
>>> degree_equal("abb", "baa")
False
>>> degree_signature("abb")
{'a': (1, 0), 'b': (1, 2)}
>>> degree_signature("baa") == {"a": (1, 2), "b": (1, 0)}
True

```

The words have identical named Grams, hence identical determinant,
minima and canonical filtration in this coefficient frame. Yet bb
occurs only in abb, while aa occurs only in baa. An exact lattice
invariant is not automatically an exact word invariant.

### Proposition: two incidence Grams recover level two

Let G_out(w) = I + MM^T and G_in(w) = I + M^TM, on the same named
frame. The latter is the outgoing Gram of the reversed word, because
reversal transposes M.

For words u and v, level-two Simon congruence is equivalent to equality
of their observed supports and both named Gram matrices.

**Proof.** Equality of supports and E gives equality of M and both Grams.
Conversely the diagonals minus one give the named outgoing and incoming
degrees, respectively. Section 3 proves that those two degree dictionaries
determine E. Support must be retained separately on a fixed frame, since
a zero row and column cannot distinguish an absent letter from an isolated
observed letter. This proves both directions.

```pycon
>>> gram(f, "abb"[::-1])
((1, 0), (0, 3))
>>> gram(f, "baa"[::-1])
((3, 0), (0, 1))
>>> gram(f, "a") == gram(f, "")
True
>>> degree_equal("a", "")
False

```

For checking rather than illustrating the geometry, do not allocate these
two dense matrices: the existing degree_signature already stores the
necessary diagonal data and support in linear space in the alphabet size.

## 5. Exact geometry of the congruence class

For distinct labels a, b,

```math
\|e_a-e_b\|_G^2=2+|d(a)-d(b)|.
```

An equal-outdegree block of r letters therefore carries an A_(r-1)
difference-root sublattice. This is more information than a boolean
congruence test, but it describes the outgoing geometry rather than
all contextual distinctions. On the observed three-letter frame:

```pycon
>>> f3 = Frame(tuple("abc"))
>>> gram(f3, "abcabc")
((4, 3, 3), (3, 4, 3), (3, 3, 4))
>>> difference_root_groups("abcabc")
{3: ('a', 'b', 'c')}
>>> d = tuple(d for _, d in ordered_degrees("abcabc"))
>>> d
(3, 3, 3)
>>> min_gram_determinant(d)
10
>>> min_gram_shortest(d)
(2, ((0, -1), (1, 1)))

```

Here all nine ordered pairs occur. The exact squared shortest length
is 2, and the proper rank-two A2 root sublattice is the canonical
first nonzero stage certified in CXL. A shortest vector is a difference
of two coefficient unit vectors. The squared covolume is 10,
not 10 squared.

## 6. Online geometry is a different query

The existing OnlineWordLattice maintains the Gram determinant and
squared first minimum as letters arrive. Its tridiagonal Gram in
first-occurrence order has diagonal h_i = 2+d_i-d_(i+1) for i<m,
h_m = 1+d_m, and adjacent entries -1. The determinant is a continuant,
and the minimum squared equals the smallest diagonal entry.
Appending a letter changes at most two diagonal entries, so a
segment tree can maintain both invariants.

```pycon
>>> from lattice_filtration_equations.online_word_lattice import OnlineWordLattice
>>> online = OnlineWordLattice()
>>> [online.append(a) for a in "abcabc"]
[(1, 1), (2, 1), (5, 1), (13, 2), (13, 2), (10, 2)]
>>> online.tridiagonal
(2, 2, 4)
>>> online.rank
3

```

The update cost is amortized O(log(m+1)) exact arithmetic operations
and O(m) integer cells with default growing capacity; integer bit
costs are not constant. The returned scalars are not a full online
congruence test. For instance, abb and baa have the same invariants.
The actual online implementation does not expose a complete named
signature; a future API could maintain it alongside the segment tree.

## 7. Beyond level two

The optional singleton product records support and ordered pairs,
not arbitrary longer subsequences. A small independent oracle makes
the boundary visible:

```python
def subsequences_up_to(word, k):
    result = {()}
    for a in word:
        result |= {s + (a,) for s in result if len(s) < k}
    return result

assert degree_equal("abab", "baba")
assert subsequences_up_to("abab", 2) == subsequences_up_to("baba", 2)
assert subsequences_up_to("abab", 3) != subsequences_up_to("baba", 3)
assert tuple("aab") in subsequences_up_to("abab", 3)
assert tuple("aab") not in subsequences_up_to("baba", 3)
```

This oracle can grow combinatorially with k and alphabet size. It is a
small-example control, not a practical replacement for Simon-trees.
A possible future research direction is a truncated higher-order
incidence representation with a proof of contextual equality and
a comparison against the published algorithm. No general-k geometric
algorithm, better asymptotic complexity, or new formal Lean theorem
is claimed here.

## 8. Reproducible checks and scope

Run the existing repository checks from an installed checkout:

```sh
python -m lattice_filtration_equations.optional_factor_examples
python -m lattice_filtration_equations.online_word_lattice --verify
python -m unittest discover -s tests -v
```

The existing small finite control compares compressed signatures
with real category states:

```pycon
>>> degree_root_check()
(364, 133)

```

It enumerates the empty word and words of length up to five over
three letters, finding 133 distinct states/signatures. The general
equivalence follows from the nesting proof rather than enumeration.
The new two-Gram interpretation is an elementary consequence of the
existing degree theorem; novelty against the literature is not
established. This chapter is a documentation and worked-example
extension, not a benchmark or a claim to reimplement the STACS paper.
