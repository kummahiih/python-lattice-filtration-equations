"""Offline finite reproducibility checks for Online lattice geometry of words, v2.

Run: python -B verify_word_lattice.py
Uses only the Python standard library. No installation, writes, or network.
The implementation is loaded directly from the repository, or from the
companion online_word_lattice.py in the archival deposit.
Finite tests do not prove the unbounded theorems or establish novelty.
"""
from itertools import permutations, product
from pathlib import Path
import runpy
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'src/lattice_filtration_equations/online_word_lattice.py'
if not SOURCE.is_file():
    SOURCE = HERE / 'online_word_lattice.py'
OnlineWordLattice = runpy.run_path(str(SOURCE))['OnlineWordLattice']


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def dense(word):
    labels = tuple(dict.fromkeys(word))
    edges = frozenset((a, b) for i, a in enumerate(word) for b in word[i+1:])
    m = [[int((a, b) in edges) for b in labels] for a in labels]
    g = tuple(tuple(int(i == j) + sum(x*y for x, y in zip(m[i], m[j]))
                    for j in range(len(labels))) for i in range(len(labels)))
    return labels, edges, m, g


def det(g):
    # Leibniz formula, independent of the segment tree and continuant.
    total = 0
    for p in permutations(range(len(g))):
        sign = (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p)))
        term = sign
        for i, j in enumerate(p):
            term *= g[i][j]
        total += term
    return total


def norm(g, x):
    return sum(x[i]*g[i][j]*x[j] for i in range(len(x)) for j in range(len(x)))


def controls(g):
    from math import isqrt
    n = len(g)
    if not n:
        return 1, None, (), set()
    upper = min(g[i][i] for i in range(n))
    r = isqrt(max(2, upper))
    values = [(norm(g, x), x) for x in product(range(-r, r+1), repeat=n)
              if 0 < sum(t*t for t in x) <= max(2, upper)]
    minimum = min(q for q, _ in values)
    roots = {x for q, x in values if q == 2}
    h = tuple(g[i][i] + g[i+1][i+1] - 2*g[i][i+1]
              for i in range(n-1)) + (g[-1][-1],)
    return det(g), minimum, h, roots


def predicted_roots(m):
    d = list(map(sum, m))
    roots = set()
    for i, a in enumerate(d):
        for sign in (-1, 1):
            if a == 1:
                roots.add(tuple(sign*int(j == i) for j in range(len(d))))
            for k in range(i+1, len(d)):
                if a == d[k]:
                    roots.add(tuple(sign*(int(j == i)-int(j == k)) for j in range(len(d))))
    return roots


def signature(word):
    # Two scans, no edge set construction.
    seen, incoming, outgoing = set(), {}, {}
    for a in word:
        incoming[a] = len(seen)
        seen.add(a)
    seen.clear()
    for a in reversed(word):
        outgoing[a] = len(seen)
        seen.add(a)
    return frozenset((a, outgoing[a], incoming[a]) for a in incoming)


def main():
    expected = ((1, 1, (1,)), (2, 1, (3, 1)), (5, 1, (3, 3, 1)),
                (13, 2, (3, 3, 2)), (13, 2, (2, 3, 3)), (10, 2, (2, 2, 4)))
    online = OnlineWordLattice()
    for a, (determinant, minimum, diagonal) in zip('abcabc', expected):
        require(online.append(a) == (determinant, minimum) and online.tridiagonal == diagonal,
                ('paper table', a))
    cache = {}
    by_state, by_signature = {}, {}
    words = prefixes = 0
    for n in range(7):
        for w in product('abc', repeat=n):
            words += 1
            labels, edges, _, _ = dense(w)
            state = (frozenset(labels), edges)
            sig = signature(w)
            require(by_state.setdefault(state, sig) == sig, ('state', w))
            require(by_signature.setdefault(sig, state) == state, ('signature', w))
            online = OnlineWordLattice()
            require((online.determinant, online.minimum_squared, online.tridiagonal) == (1, None, ()), 'empty')
            for i, a in enumerate(w, 1):
                labels, _, m, g = dense(w[:i])
                if g not in cache:
                    cache[g] = controls(g)
                determinant, minimum, h, roots = cache[g]
                require(predicted_roots(m) == roots, ('roots', w[:i]))
                require(online.append(a) == (determinant, minimum), ('invariants', w[:i]))
                require(online.rank == len(labels) and online.tridiagonal == h, ('diagonal', w[:i]))
                prefixes += 1
    require((words, prefixes) == (1093, 6015), (words, prefixes))
    require(len(by_state) == len(by_signature) == 152 and len(cache) == 21, 'class and Gram counts')
    require(signature('abb') != signature('baa'), 'named collision')
    require(dense('abb')[3] == dense('baa')[3], 'Gram collision')
    # Capacity growth beyond the ternary exhaustive cases; compare exact dense control.
    for capacity in (1, 8):
        online = OnlineWordLattice(capacity=capacity)
        for i, a in enumerate('abcdeabcdea', 1):
            _, _, m, g = dense('abcdeabcdea'[:i])
            determinant, minimum, h, roots = controls(g)
            require(online.append(a) == (determinant, minimum), ('capacity', capacity, i))
            require(online.tridiagonal == h and predicted_roots(m) == roots, ('capacity detail', capacity, i))
    print('PASS: paper table (6 rows)')
    print(f'PASS: {words} words, {prefixes} nonempty prefix checks; {len(cache)} distinct ordered Grams')
    print(f'PASS: {len(by_state)} named level-two classes; two-scan signature agrees with explicit states')
    print('PASS: norm-two root classification, Gram collision, and 22 capacity-control prefixes')
    print('Scope: finite exact regression evidence only; not a formal proof or performance benchmark.')


if __name__ == '__main__':
    main()
