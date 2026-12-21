"""Online exact invariants for the level-two word lattice G=I+MM^T.

Research prototype inspired by Esko Ukkonen's On-line construction of
suffix trees, Algorithmica 14 (1995), 249–260, DOI 10.1007/BF01206331.
For Simon congruence see Gawrychowski et al., STACS 2021, DOI
10.4230/LIPIcs.STACS.2021.34. This is not a suffix-tree algorithm.

Run python -m lattice_filtration_equations.online_word_lattice --verify
for exhaustive reference tests.
No external dependencies. Complexity counts exact arithmetic operations,
not bit operations. Hashable letters with expected constant-time lookup.
"""
from itertools import product
import argparse
from math import isqrt

IDENTITY = (1, 0, 0, 1)


def multiply(left, right):
    a,b,c,d = left
    e,f,g,h = right
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def combine(left, right):
    # Transfer matrices apply in sequence order: right after left.
    a, x = left
    b, y = right
    return multiply(b, a), (y if x is None else x if y is None else min(x,y))


class OnlineWordLattice:
    """Append-only lattice on observed letters, in first-occurrence order.

    determinant is the Gram determinant (squared covolume).
    minimum_squared is None for the empty lattice.
    """
    def __init__(self, capacity=1):
        if capacity < 1:
            raise ValueError('capacity must be positive')
        self._size = 1 << (capacity-1).bit_length()
        self._tree = [(IDENTITY, None)] * (2*self._size)
        self._last = {}
        self._h = []

    def _grow(self):
        self._size *= 2
        self._tree = [(IDENTITY, None)] * (2*self._size)
        for i, a in enumerate(self._h):
            self._tree[self._size+i] = ((a,-1,1,0), a)
        for i in range(self._size-1,0,-1):
            self._tree[i] = combine(self._tree[2*i], self._tree[2*i+1])

    def _set(self, i, a):
        self._h[i] = a
        j = self._size+i
        self._tree[j] = ((a,-1,1,0), a)
        while j > 1:
            j //= 2
            self._tree[j] = combine(self._tree[2*j],self._tree[2*j+1])

    @property
    def rank(self):
        return len(self._h)

    @property
    def determinant(self):
        return self._tree[1][0][0]

    @property
    def minimum_squared(self):
        return self._tree[1][1]

    @property
    def tridiagonal(self):
        return tuple(self._h)

    def append(self, a):
        """Update in O(log(rank+1)) arithmetic operations amortized.

        With a preallocated capacity C at least the alphabet size, tree
        updates take O(log(C+1)) worst-case arithmetic operations and
        O(C) storage, apart from expected hash lookup cost.
        Returns (Gram determinant, squared shortest nonzero length).
        """
        m = self.rank
        if a not in self._last:
            if m == self._size:
                self._grow()
            if m:
                self._set(m-1,self._h[-1]+2)
            self._h.append(1)
            self._set(m,1)
        else:
            r = self._last[a]
            if r < m:
                if r:
                    self._set(r-1,self._h[r-1]-1)
                self._set(m-1,self._h[-1]+1)
        # Number of first occurrences strictly before this occurrence.
        # For a new letter m excludes itself, which is essential for loops.
        self._last[a] = m
        return self.determinant, self.minimum_squared


def reference_gram(word):
    """Build the dense reference Gram and diagonal from a finite iterable."""
    word = tuple(word)
    labels = tuple(dict.fromkeys(word))
    edges = {(a,b) for i,a in enumerate(word) for b in word[i+1:]}
    matrix = [[int((a,b) in edges) for b in labels] for a in labels]
    gram = [[int(i==j)+sum(a*b for a,b in zip(u,v))
             for j,v in enumerate(matrix)] for i,u in enumerate(matrix)]
    degrees = [sum(row) for row in matrix]
    h = tuple([2+a-b for a,b in zip(degrees,degrees[1:])]
              + ([1+degrees[-1]] if degrees else []))
    return gram,h


def bareiss(matrix):
    """Independent exact dense determinant; SPD means no pivoting needed."""
    if not matrix:
        return 1
    a = [row[:] for row in matrix]
    prev = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                numerator = pivot*a[i][j]-a[i][k]*a[k][j]
                q,r = divmod(numerator,prev)
                if r:
                    raise AssertionError("Inexact division in the Bareiss determinant")
                a[i][j] = q
        prev = pivot
    return a[-1][-1]


def shortest_dense(gram):
    if not gram:
        return None
    n = len(gram)
    bound = min(gram[i][i] for i in range(n))
    # G >= I, so this finite box contains every possible better vector.
    for x in product(range(-isqrt(bound),isqrt(bound)+1),repeat=n):
        if not any(x) or sum(t*t for t in x)>bound:
            continue
        q = sum(x[i]*gram[i][j]*x[j] for i in range(n) for j in range(n))
        bound = min(bound,q)
    return bound


def verify(alphabet_size=4,max_length=8):
    """Count verified prefixes and distinct Grams, even under python -O."""
    cache = {}
    count = 0
    for n in range(1,max_length+1):
        for w in product(range(alphabet_size),repeat=n):
            online = OnlineWordLattice()
            if (online.determinant, online.minimum_squared) != (1, None):
                raise AssertionError("Incorrect invariants for the empty word")
            for i,a in enumerate(w):
                got = online.append(a)
                gram,h = reference_gram(w[:i+1])
                key = tuple(map(tuple,gram))
                if key not in cache:
                    cache[key] = bareiss(gram), shortest_dense(gram)
                actual = got, online.tridiagonal
                expected = cache[key], h
                if actual != expected:
                    raise AssertionError(
                        f"Prefix {w[:i+1]} gave {actual}, expected {expected}")
                count += 1
    return count,len(cache)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    if args.verify:
        count,shapes=verify()
        print(f'PASS: {count:,} prefix checks; {shapes} distinct ordered Gram matrices.')
    else:
        online=OnlineWordLattice()
        prefix=''
        for a in 'abcabc':
            prefix+=a
            determinant,minimum=online.append(a)
            print(prefix,online.tridiagonal,determinant,minimum)
