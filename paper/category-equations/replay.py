"""Exact finite checks for the collection paper, using only Python 3.10+.

Run with python -I -S -B paper/category-equations/replay.py from the project root.
The checks cover the examples and bounded enumerations, not the general proofs.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def check(condition, witness):
    if not condition:
        raise AssertionError(witness)


def determinant(matrix):
    """Cofactor expansion for the tiny exact matrices in this replay."""
    if not matrix:
        return 1
    return sum(
        (-1)**j * entry * determinant([r[:j] + r[j + 1:] for r in matrix[1:]])
        for j, entry in enumerate(matrix[0])
    )


def word_state(word):
    """Read scattered pairs directly from positions, including repeated labels."""
    return frozenset(word), frozenset(combinations(word, 2))


def multiply(left, right):
    a, e = left
    b, f = right
    return a | b, e | f | frozenset(product(a, b))


def gram(state):
    support, edges = state
    labels = sorted(support)
    rows = [{j for j in labels if (i, j) in edges} for i in labels]
    return [[int(i == j) + len(u & v) for j, v in enumerate(rows)]
            for i, u in enumerate(rows)]


def observe(state):
    return determinant(gram(state))


def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def states(frame):
    for support in subsets(frame):
        for edges in subsets(product(support, repeat=2)):
            yield support, edges


def probe_signature(state, frame):
    """Evaluate the actual flanking words without consulting any predicted bit."""
    sides = [word_state(tuple(a for a in frame if a != i) * 2) for i in frame]
    return tuple(observe(multiply(multiply(left, state), right))
                 for left, right in product(sides, repeat=2))


def check_states():
    frame = "abc"
    signatures = set()
    probes = 0
    for state in states(frame):
        support, edges = state
        signature = probe_signature(state, frame)
        for (i, j), value in zip(product(frame, repeat=2), signature, strict=True):
            expected = 5 if i == j and i not in support else 10 if (i, j) in edges else 13
            check(value == expected, (state, i, j, value))
            probes += 1
        check(signature not in signatures, state)
        signatures.add(signature)
    check((len(signatures), probes) == (567, 5103), "ternary enumeration")
    return len(signatures), probes


def check_binary():
    x, y = map(word_state, ("aba", "abab"))
    check(y[1] - x[1] == {("b", "b")}, (x, y))
    count = 0
    for left, right in product(states("ab"), repeat=2):
        values = [observe(multiply(multiply(left, w), right)) for w in (x, y)]
        check(values == [5, 5], (left, right, values))
        count += 1
    check(count == 441, count)
    check(probe_signature(x, "abc") != probe_signature(y, "abc"), "fresh label")
    return count


def reconstruct(word):
    """Recover a word relation from its support and 2n−1 one-sided observations."""
    frame = sorted(set(word))
    n = len(frame)
    if n < 3:
        raise ValueError("use at least three observed labels")
    base = 1 + n*(n-1)
    inverse = {base*(1 + h) - (n-1)*h*h: h for h in range(n + 1)}
    check(len(inverse) == n + 1, n)
    rows, heights = {}, {}
    for a in frame:
        side = "".join(b for b in frame if b != a)
        rows[a] = inverse[observe(word_state(side + word))]
        if a != frame[-1]:
            heights[a] = inverse[observe(word_state(word + side))]
    heights[frame[-1]] = sum(rows.values()) - sum(heights.values())
    check(0 <= heights[frame[-1]] <= n, heights)
    order = sorted(frame, key=rows.get, reverse=True)
    edges = frozenset((i, j) for j in frame for i in order[:heights[j]])
    degrees = Counter(i for i, _ in edges)
    check(all(degrees[i] == rows[i] for i in frame), (word, rows, degrees))
    return edges


def check_words():
    count = 0
    for length in range(7):
        for letters in product("abc", repeat=length):
            if len(set(letters)) == 3:
                word = "".join(letters)
                check(reconstruct(word) == word_state(word)[1], word)
                count += 1
    check(count == 732, count)
    return count


def flag_example():
    """Planar index for the prescribed line through (1, −1)."""
    results = []
    for word in ("abb", "baa", "abba", "baaa"):
        g = gram(word_state(word))
        d = determinant(g)
        a = g[0][0] + g[1][1] - 2*g[0][1]
        index = isqrt(a*a // d) + 1
        check((index - 1)**2 * d <= a*a < index**2 * d, word)
        results.append((d, index))
    check(gram(word_state("abb")) == gram(word_state("baa")), "outgoing Gram")
    check(results == [(3, 2), (3, 2), (5, 1), (3, 2)], results)
    return results


def sieve_example():
    labels = range(1, 13)
    arrows = {(i, j) for i, j in combinations(labels, 2) if j % i == 0}
    hub = {(i, j) for i, j in arrows if i == 1}
    parents = {}
    for i, j in sorted(arrows - hub):
        parents.setdefault(j, i)

    def even_agreement(mapping):
        graph = hub | {(p, j) for j, p in mapping.items()}
        check(graph <= arrows, graph)
        degrees = Counter(v for edge in graph for v in edge)
        return Fraction(sum(d*d for v, d in degrees.items() if v % 2 == 0),
                        sum(d*d for d in degrees.values()))

    p = even_agreement(parents)
    q = even_agreement({**parents, 6: 3})
    check((p, q) == (Fraction(14, 47), Fraction(45, 182)), (p, q))
    # The walk uses all strict-divisor edges. Only the report is filtered.
    degree_sum = 2 * len(arrows)
    origins = {1} | {j for i, j in arrows if i == 3}
    retained = {v for v in origins if v % 2}
    deleted = origins - retained
    check((degree_sum, retained, deleted) == (46, {1, 9}, {6, 12}), origins)
    bit = len(retained) - len(deleted)
    check(bit == (12 // 3) % 2, bit)
    return p, q, degree_sum, bit


def jump_example():
    """Enumerate individual events and difference actual digits of k and k−1."""
    x, t, depth = 12, 4, 2
    counts = Counter()
    rows = []
    for n in range(3, 2*x, 2):
        if n*t < x:
            continue
        for k in range(x // n + 1, (2*x - 1) // n + 1):
            valuation = (k & -k).bit_length() - 1
            counts[min(valuation, depth)] += 1
            jumps = [(k >> j) % 2 - ((k - 1) >> j) % 2 for j in range(depth)]
            rows.append(jumps + [-1])
    weights = tuple(counts[i] for i in range(depth + 1))
    columns = list(zip(*rows))
    g = [[sum(a*b for a, b in zip(u, v)) for v in columns] for u in columns]
    check(weights == (10, 4, 1), weights)
    check(g == [[15, -3, -5], [-3, 5, -3], [-5, -3, 15]], g)
    d = determinant(g)
    check(d == 640, d)
    return weights, d


def spacing_example():
    """Check support geometry and substitute into the two published bounds."""
    a, b = 7, 1
    u, v = (27, 75, 123), (5, 55, 95)
    levels, orthogonal = 30*(3*b + 2), 30*(4*b + 2)
    check((levels, orthogonal) == (150, 180), (levels, orthogonal))
    check(all(i % 6 == 3 for i in u), u)
    check(all(i % 30 in (5, 25) for i in v), v)
    sites = sorted(u + v)
    check(tuple(sites[::2]) == v and tuple(sites[1::2]) == u, sites)
    gaps = [y - x for x, y in zip(sites, sites[1:] + [sites[0] + levels])]
    check(len(u) == len(v) == 2*b + 1 and min(gaps) > 2*a, gaps)
    return min(gaps), levels, orthogonal


def main():
    states_checked, probes = check_states()
    print(f"{states_checked} states, {probes} probes, {check_binary()} binary context pairs")
    words = check_words()
    print(f"{words} full-support words, {5*words} one-sided probes")
    print("abb, baa, abba, baaa (determinant, index)", flag_example())
    p, q, total, bit = sieve_example()
    print(f"Even agreements {p} and {q}, unpruned L={total}, arrival 3 bit={bit}")
    weights, d = jump_example()
    print(f"Jump weights {weights}, Gram determinant {d}")
    gap, levels, orthogonal = spacing_example()
    print(f"Alternating supports, minimum gap {gap}, formula values {levels} and {orthogonal} levels")


if __name__ == "__main__":
    main()
