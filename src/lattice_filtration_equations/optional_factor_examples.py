"""Exploratory optional-factor products using the real category API.

The word model is a reference for singleton factors, not a replacement
for the upstream operators. All metrics are on an explicit fixed frame.
"""
from ._rational import native_rational
from functools import reduce
from itertools import product
from operator import mul

from sympy import Matrix, Rational, pi

from .categorical_foundations import Frame, State
from .semantics import context_equal
from .graph_completion import framed_gram
from .filtration import canonical_filtration
from .geometry import geometric_from_operator, generator_vectors, generator_gram, t


def word_state(word):
    """Independent model: singleton support and ordered two-letter subsequences."""
    w = tuple(word)
    support = frozenset(w)
    edges = frozenset((a, b) for i, a in enumerate(w) for b in w[i+1:])
    return State(support, support, edges, True)


def optional_product(frame, word):
    """Build actual (C(a)+I)*... terms and check the independent word model."""
    w = tuple(word)
    if not set(w) <= frame.universe:
        raise ValueError("Word outside frame")
    term = reduce(mul, (frame.C(a) + frame.I for a in w), frame.unit)
    if frame.state(term) != word_state(w):
        raise AssertionError("Optional product differs from subsequence model")
    return term


def endpoints(word):
    """Retain first and last occurrence; singleton occurrences are retained once."""
    w = tuple(word)
    first, last = {}, {}
    for i, a in enumerate(w):
        first.setdefault(a, i)
        last[a] = i
    keep = set(first.values()) | set(last.values())
    return tuple(a for i, a in enumerate(w) if i in keep)


def minimal_factors(frame, word):
    """Construct a shortest singleton factorization and verify its lower bound."""
    w = tuple(word)
    target = optional_product(frame, w)
    reduced = endpoints(w)
    state = frame.state(target)
    lower = len(state.sinks) + sum((a, a) in state.edges for a in state.sinks)
    if len(reduced) != lower or not context_equal(target, optional_product(frame, reduced)):
        raise AssertionError("Minimal factor certificate failed")
    return reduced


def gram(frame, word, regularizer=1):
    """Keep isolated labels and zero rows so the lattices share a coefficient frame."""
    return framed_gram(optional_product(frame, word), frame.labels, frame.labels,
                       regularizer)


def determinant_polynomial(frame, word, variable):
    """Characteristic-style regularizer polynomial on the fixed coefficient frame."""
    from sympy import eye
    m = Matrix(gram(frame, word)) - eye(len(frame.labels))
    return (m + variable * eye(len(frame.labels))).det().expand()


def _finite_word_frame(alphabet, max_length):
    """Freeze a finite alphabet once and validate the enumeration bound."""
    if type(max_length) is not int or max_length < 0:
        raise ValueError("Expected a nonnegative integer maximum word length")
    return Frame(alphabet)


def exhaustive_check(alphabet="abc", max_length=5):
    """Finite control of contextual classes, shortest lengths and square saturation.

    Includes the empty word, also when the alphabet or length bound is empty.
    """
    frame = _finite_word_frame(alphabet, max_length)
    shortest = {}
    representatives = {}
    count = 0
    for n in range(max_length + 1):
        for w in product(frame.labels, repeat=n):
            term = optional_product(frame, w)
            state = frame.state(term)
            shortest.setdefault(state, n)
            rep = representatives.setdefault(state, term)
            if not context_equal(rep, term):
                raise AssertionError("State class not contextual")
            if len(minimal_factors(frame, w)) != shortest[state]:
                raise AssertionError("Reduction not shortest")
            squared = term * term
            if not context_equal(squared, squared * term):
                raise AssertionError("Square not stable")
            count += 1
    return count, len(shortest)


def rotation_case(x, y):
    """Return actual term and Gram after exact rotations; collisions deduplicate."""
    I, _, C = geometric_from_operator(2)
    a = C((1, 0))
    term = (t(a, x) + I) * (t(a, y) + I)
    return term, generator_gram(term)


def shear_case(x, y):
    """Build the exact sheared coordinate columns in a single connector.

    This is not a new shear operator. The two independent elementary
    shears send e1 to (1,x) and e2 to (y,1).
    """
    I, _, C = geometric_from_operator(2)
    term = (C((1, x)) + I) * (C((y, 1)) + I)
    return term, generator_gram(term)


def degree_signature(word):
    """Two linear scans; sparse dictionaries on observed letters only.

    Incoming degree counts distinct letters before the last occurrence;
    outgoing degree counts distinct letters after the first occurrence.
    Expected linear time for hashable labels with constant-time hashing.
    """
    w = tuple(word)
    incoming, outgoing = {}, {}
    seen = set()
    for a in w:
        incoming[a] = len(seen)
        seen.add(a)
    seen.clear()
    for a in reversed(w):
        outgoing[a] = len(seen)
        seen.add(a)
    return {a: (outgoing[a], incoming[a]) for a in incoming}


def degree_equal(left, right):
    """Exact level-two congruence without materializing the edge set."""
    return degree_signature(left) == degree_signature(right)


def difference_root_groups(word):
    """Group observed labels whose outgoing neighborhoods are identical.

    Nested neighborhoods make equal cardinalities equivalent to equality.
    A group of m labels contributes an A_(m-1) difference-root lattice.
    Singleton groups are retained for diagnosis.
    """
    groups = {}
    for a, (outdegree, _) in degree_signature(word).items():
        groups.setdefault(outdegree, []).append(a)
    return {d: tuple(labels) for d, labels in groups.items()}


def degree_root_check(alphabet="abc", max_length=5):
    """Cross-check compressed signatures and difference roots against actual API.

    Includes the empty word, even on an empty alphabet (no Gram rows).
    """
    frame = _finite_word_frame(alphabet, max_length)
    by_state, by_signature = {}, {}
    count = 0
    for n in range(max_length + 1):
        for w in product(frame.labels, repeat=n):
            state = frame.state(optional_product(frame, w))
            sig = frozenset(degree_signature(w).items())
            if by_state.setdefault(state, sig) != sig:
                raise AssertionError("Equal states have different signatures")
            if by_signature.setdefault(sig, state) != state:
                raise AssertionError("Signature is not injective on states")
            g = gram(frame, w) if frame.labels else ()
            degrees = dict(sig)
            for i, a in enumerate(frame.labels):
                if a not in state.sinks:
                    continue
                actual_in = sum(v == a for u, v in state.edges)
                actual_out = sum(u == a for u, v in state.edges)
                if degrees[a] != (actual_out, actual_in):
                    raise AssertionError("Incorrect degree signature")
                for j, b in enumerate(frame.labels):
                    if i != j and b in state.sinks:
                        expected = 2 + abs(degrees[a][0] - degrees[b][0])
                        if g[i][i] + g[j][j] - 2*g[i][j] != expected:
                            raise AssertionError("Difference-root identity failed")
            count += 1
    return count, len(by_signature)


def repeated_cycle_flag():
    """A2 difference roots form the proper canonical stage of abcabc."""
    from .coupled_examples import certify_flag
    frame = Frame(tuple("abc"))
    g = gram(frame, "abcabc")
    return certify_flag(g, ((1,-1,0), (0,1,-1), (0,0,1)), (0,2,3))


def ordered_degrees(word):
    """Bucket-sort observed letters by outdegree in expected linear time."""
    sig = degree_signature(word)
    buckets = [[] for _ in range(len(sig)+1)]
    for a, (d, _) in sig.items():
        buckets[d].append(a)
    return tuple((a, d) for d, group in enumerate(buckets) for a in group)


def _degrees(degrees):
    d = tuple(degrees)
    if any(type(x) is not int or x < 0 for x in d) or any(
            a > b for a,b in zip(d,d[1:])):
        raise ValueError("Expected sorted nonnegative integer degrees")
    return d


def min_gram_norm(degrees, coefficients):
    """Exact squared norm by suffix sums, without a matrix."""
    d = _degrees(degrees)
    x = tuple(coefficients)
    if len(x) != len(d) or any(type(a) is not int for a in x):
        raise ValueError("Expected one integer per degree")
    suffix = 0
    result = 0
    for i in reversed(range(len(d))):
        suffix += x[i]
        gap = d[i] - (d[i-1] if i else 0)
        result += x[i]**2 + gap*suffix**2
    return result


def min_gram_determinant(degrees):
    """Continuant of the unimodular tridiagonal basis Gram."""
    d = _degrees(degrees)
    if not d:
        return 1
    prev, cur = 1, 1+d[0]
    for a,b in zip(d,d[1:]):
        prev, cur = cur, (2+b-a)*cur-prev
    return cur


def min_gram_solve(degrees, rhs):
    """Apply the inverse to one vector in linear exact-rational operations."""
    from fractions import Fraction as F
    d = _degrees(degrees)
    b = tuple(map(native_rational, rhs))
    if len(b) != len(d) or any(type(v) not in (int,F) for v in b):
        raise ValueError("Expected one exact rational per degree")
    if not d:
        return ()
    # H = U^T G U where columns of U are e0 and adjacent differences.
    # Solve H y = U^T b, then x = U y.
    diagonal = [F(1+d[0])] + [F(2+v-u) for u,v in zip(d,d[1:])]
    z = [F(b[0])] + [F(v-u) for u,v in zip(b,b[1:])]
    for i in range(1,len(d)):
        diagonal[i] -= 1/diagonal[i-1]
        z[i] += z[i-1]/diagonal[i-1]
    y = [F(0)]*len(d)
    y[-1] = z[-1]/diagonal[-1]
    for i in reversed(range(len(d)-1)):
        y[i] = (z[i]+y[i+1])/diagonal[i]
    return tuple(y[i]-(y[i+1] if i+1<len(d) else 0)
                 for i in range(len(d)))


def min_gram_shortest(degrees):
    """Exact squared minimum and one sparse coordinate witness."""
    d = _degrees(degrees)
    if not d:
        raise ValueError("Positive rank required")
    best, vector = 1+d[0], ((0,1),)
    for i in range(1,len(d)):
        q = 2+d[i]-d[i-1]
        if q < best:
            best, vector = q, ((i-1,-1),(i,1))
    return best, vector


def min_gram_minima_basis(degrees):
    """Sparse integral basis realizing all successive minima.

    Each entry is (squared norm, nonzero (index, coefficient) pairs).
    Output is in coordinate order, not sorted by squared norm.
    """
    d = _degrees(degrees)
    basis = []
    for i, a in enumerate(d):
        if i == 0 or d[i-1] == 0:
            basis.append((1+a, ((i,1),)))
        else:
            basis.append((2+a-d[i-1], ((i-1,-1),(i,1))))
    return tuple(basis)


def root_quotient(degrees):
    """Degree-block sizes and exact quotient Gram, in distinct degree order.

    This materializes only the quotient matrix, not the original matrix.
    The compressed representation is the returned (degree, multiplicity) pairs.
    """
    from itertools import groupby
    from fractions import Fraction as F
    blocks = tuple((d, sum(1 for _ in group))
                   for d, group in groupby(_degrees(degrees)))
    q = tuple(tuple(F(min(a,b)) + (F(1,m) if i==j else 0)
                    for j,(b,_) in enumerate(blocks))
              for i,(a,m) in enumerate(blocks))
    return blocks, q


def min_gram_check(alphabet="abc", max_length=5):
    """Actual graph Gram and independent bounded integer-vector controls.

    Checks nonempty words only; an empty alphabet or zero bound visits none.
    """
    from math import prod
    frame = _finite_word_frame(alphabet, max_length)
    count = 0
    for n in range(1,max_length+1):
        for w in product(frame.labels, repeat=n):
            ordered = ordered_degrees(w)
            labels = tuple(a for a,d in ordered)
            degrees = tuple(d for a,d in ordered)
            actual = Matrix(framed_gram(optional_product(frame,w),labels,labels))
            expected = Matrix(len(degrees),len(degrees),
                              lambda i,j: min(degrees[i],degrees[j])+int(i==j))
            if actual != expected or actual.det() != min_gram_determinant(degrees):
                raise AssertionError("Min Gram or determinant mismatch")
            b = tuple(range(1,len(degrees)+1))
            if actual*Matrix(min_gram_solve(degrees,b)) != Matrix(b):
                raise AssertionError("Exact inverse application mismatch")
            shortest, sparse = min_gram_shortest(degrees)
            witness = [dict(sparse).get(i,0) for i in range(len(degrees))]
            if min_gram_norm(degrees,witness) != shortest:
                raise AssertionError("Shortest witness mismatch")
            # Since G >= I, every vector with squared norm at most
            # max basis norm lies inside this coefficient box.
            from math import isqrt
            basis = min_gram_minima_basis(degrees)
            bound = max(q for q,_ in basis)
            candidates = []
            for x in product(range(-isqrt(bound),isqrt(bound)+1),repeat=len(degrees)):
                if not any(x) or sum(a*a for a in x) > bound:
                    continue
                q = min_gram_norm(degrees,x)
                v = Matrix(x)
                if q != (v.T*actual*v)[0]:
                    raise AssertionError("Norm mismatch")
                if q <= bound:
                    candidates.append((q,x))
            if min(q for q,_ in candidates) != shortest:
                raise AssertionError("Shortest bound mismatch")
            # The rank of all vectors at each basis threshold must equal
            # the number of proposed successive minima at or below it.
            for threshold in set(q for q,_ in basis):
                vectors = [x for q,x in candidates if q <= threshold]
                if Matrix(vectors).rank() != sum(q <= threshold for q,_ in basis):
                    raise AssertionError("Successive minima mismatch")
            bmat = Matrix([tuple(dict(s).get(i,0) for i in range(len(degrees)))
                           for _,s in basis])
            if abs(bmat.det()) != 1 or any(
                    min_gram_norm(degrees,tuple(map(int,row))) != q
                    for row,(q,_) in zip(bmat.tolist(),basis)):
                raise AssertionError("Basis witness mismatch")
            blocks, q = root_quotient(degrees)
            if Matrix(q).det()*prod(m for _,m in blocks) != actual.det():
                raise AssertionError("Root quotient determinant mismatch")
            count += 1
    return count


def factor_degrees(degrees):
    """Recover one singleton optional-factor word from named outgoing degrees.

    Return None if no such word on exactly these labels exists. A valid
    signature is reconstructed in a linear number of operations, using
    degree buckets and at most two occurrences of each label.
    """
    m = len(degrees)
    buckets = [[] for _ in range(m+1)]
    for a,d in degrees.items():
        if type(d) is not int or not 0 <= d <= m:
            return None
        buckets[d].append(a)
    ordered = tuple(a for group in reversed(buckets) for a in group)
    word = []
    closed = 0
    for j,a in enumerate(ordered,1):
        target = m-degrees[a]
        if target > j:
            return None
        while closed < min(target,j-1):
            word.append(ordered[closed])
            closed += 1
        word.append(a)
        if target == j:
            # First and last occurrence coincide.
            closed += 1
    word.extend(ordered[closed:])
    return tuple(word)


def factor_gram(labels, matrix):
    """Recognize G=I+min(d_i,d_j) in the supplied coefficient basis.

    Read the complete dense input; no claim of recognition up to arbitrary
    unimodular basis changes. The resulting word need not be unique.
    """
    labels = tuple(labels)
    g = tuple(tuple(row) for row in matrix)
    m = len(labels)
    if len(set(labels)) != m or len(g) != m or any(
            len(row) != m or any(type(v) is not int for v in row)
            for row in g):
        raise ValueError("Expected distinct labels and square integer Gram")
    d = tuple(g[i][i]-1 for i in range(m))
    word = factor_degrees(dict(zip(labels,d)))
    if word is None:
        return None
    if any(g[i][j] != min(d[i],d[j])+int(i==j)
           for i in range(m) for j in range(m)):
        return None
    return word


def factor_recognition_check(max_rank=3):
    """Compare recognition with exhaustive independently generated words.

    First/last occurrence reduction ensures words of length <= 2m
    suffice. Check every possible named degree vector in the bounded frame.
    """
    checked = 0
    for m in range(1,max_rank+1):
        labels = tuple(range(m))
        frame = Frame(labels)
        observed = set()
        for length in range(m,2*m+1):
            for w in product(labels,repeat=length):
                if len(set(w)) != m:
                    continue
                state = word_state(w)
                observed.add(tuple(sum(a==u for u,v in state.edges) for a in labels))
        for d in product(range(m+1),repeat=m):
            g = tuple(tuple(min(a,b)+int(i==j) for j,b in enumerate(d))
                      for i,a in enumerate(d))
            word = factor_gram(labels,g)
            if (word is not None) != (d in observed):
                raise AssertionError("Recognition disagrees with word enumeration")
            if word is not None:
                if set(word) != set(labels) or len(word)>2*m or gram(frame,word)!=g:
                    raise AssertionError("Reconstructed Gram mismatch")
            checked += 1
    return checked


def main():
    frame = Frame(tuple("ab"))
    for w in ("ab", "aab", "abb", "aba", "abab", "baba"):
        g = gram(frame, w)
        stages = canonical_filtration(g)
        print(w, "edges", sorted(frame.state(optional_product(frame, w)).edges),
              "Gram", g, "det", Matrix(g).det(),
              "ranks", [s.rank for s in stages])
    print("exhaustive words/classes:", exhaustive_check())
    print("degree/root checks:", degree_root_check())
    print("factor recognition checks:", factor_recognition_check())
    print("repeated cycle flag:", repeated_cycle_flag().canonical)
    degrees = tuple(d for _,d in ordered_degrees("abacabad"))
    print("degrees:", degrees, "det:", min_gram_determinant(degrees),
          "shortest:", min_gram_shortest(degrees))
    for name, result in (
        ("rotation 60 degrees", rotation_case(0, pi/3)),
        ("rotation 180 degrees", rotation_case(0, pi)),
        ("shear dependent", shear_case(2, Rational(1, 2))),
        ("shear collision", shear_case(1, 1)),
    ):
        term, g = result
        print(name, generator_vectors(term), "Gram determinant", g.det())


if __name__ == "__main__":
    main()
