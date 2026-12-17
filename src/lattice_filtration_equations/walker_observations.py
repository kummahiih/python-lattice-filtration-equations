#!/usr/bin/env python3
"""Verify the chapter on graph zeta functions and partial observations.

Python 3.10+ standard library only. Run this file or the walker_zeta example.
All pass/fail decisions use exact integers or rational numbers. The starting
vectors and bounding masks were found numerically, then frozen as data.
Graph data are unweighted supports from NetworkX 3.5, generators/social.py
https://github.com/networkx/networkx/blob/networkx-3.5/networkx/generators/social.py
Numbering is 0-based for Zachary and alphabetical for the Florentine graph.
The license for the source graph data is reproduced at the end.
"""
from fractions import Fraction as F
from math import comb, lcm, sqrt


KARATE = [[1, 0], [2, 0], [2, 1], [3, 0], [3, 1], [3, 2], [4, 0], [5, 0], [6, 0], [6, 4], [6, 5],
    [7, 0], [7, 1], [7, 2], [7, 3], [8, 0], [8, 2], [9, 2], [10, 0], [10, 4], [10, 5],
    [11, 0], [12, 0], [12, 3], [13, 0], [13, 1], [13, 2], [13, 3], [16, 5], [16, 6],
    [17, 0], [17, 1], [19, 0], [19, 1], [21, 0], [21, 1], [25, 23], [25, 24], [27, 2],
    [27, 23], [27, 24], [28, 2], [29, 23], [29, 26], [30, 1], [30, 8], [31, 0], [31,
    24], [31, 25], [31, 28], [32, 2], [32, 8], [32, 14], [32, 15], [32, 18], [32, 20],
    [32, 22], [32, 23], [32, 29], [32, 30], [32, 31], [33, 8], [33, 9], [33, 13], [33,
    14], [33, 15], [33, 18], [33, 19], [33, 20], [33, 22], [33, 23], [33, 26], [33, 27],
    [33, 28], [33, 29], [33, 30], [33, 31], [33, 32]]

FAMILIES = ['Acciaiuoli', 'Albizzi', 'Barbadori', 'Bischeri', 'Castellani', 'Ginori', 'Guadagni',
    'Lamberteschi', 'Medici', 'Pazzi', 'Peruzzi', 'Ridolfi', 'Salviati', 'Strozzi',
    'Tornabuoni']
FLORENCE = [[0, 8], [4, 10], [4, 13], [4, 2], [8, 2], [8, 11], [8, 14], [8, 1], [8, 12], [12, 9],
    [10, 13], [10, 3], [13, 11], [13, 3], [11, 14], [14, 6], [1, 5], [1, 6], [3, 6], [6,
    7]]

# Signed starting measures. Add x/(4*sum(degrees)) to stationarity.
X, Y = [[-15, -8, -1, -2, -3, -1, 4, 3, 3, 1, 3, 1, 2, 4, 2, 2, -1, 2, 2, 3, 2, 2, 2, 5, 2, -1,
    1, 1, 1, 0, 2, 5, -9, -14], [-6, -3, -6, 0, 6, 7, -6, 2, 2, 2, -6, 0, 1, 3, 1, 1,
    -1, 1, 1, 2, 1, 1, 1, -4, -4, 4, 0, 6, 2, 3, 1, 1, -2, -11]]
Z = [1, 2, 1, 1, 0, -1, -3, 1, -4, -1, 0, 0, 2, 0, 1]

# Four witnesses for the impossibility of one fixed start.
U, V, SCALE, MASKS = [[1, 2, 0, 0, 0, 0, 0, -1, -2, -2, 0, -2, -1, -2, -4, -4, 1, -2, -4, -3, -4, -2, -4, -1,
    1, 1, -1, -1, -1, -1, -2, -2, 3, 3], [0, 0, 2, 0, 0, 0, 0, -1, -1, -2, 0, 0, 0, -1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 6, -6, 2, -6, -2, -3, 0, 1, -1, 1], 25, [[[0, 0, 1000,
    1000, 742, 1000, 1000, 1000, 0, 425, 742, 1000, 1000, 0, 0, 0, 1000, 143, 0, 0, 0,
    143, 0, 805, 1000, 1000, 1000, 1000, 1000, 1000, 0, 0, 0, 0], 773], [[0, 0, 1000,
    1000, 744, 1000, 1000, 1000, 0, 994, 721, 1000, 1000, 0, 0, 0, 1000, 701, 0, 0, 0,
    701, 0, 1000, 139, 1000, 1000, 0, 1000, 1000, 0, 0, 0, 0], 199], [[0, 0, 0, 1000,
    118, 1000, 1000, 1000, 1000, 1000, 118, 1000, 1000, 0, 538, 538, 1000, 1000, 538, 0,
    538, 1000, 538, 0, 0, 0, 1000, 0, 1000, 0, 1000, 74, 0, 0], 2555], [[0, 0, 1000,
    1000, 449, 1000, 1000, 1000, 1000, 1000, 449, 1000, 1000, 77, 0, 0, 1000, 461, 0, 0,
    0, 461, 0, 0, 1000, 0, 1000, 1000, 1000, 1000, 103, 0, 0, 0], 383]]]


def _require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def _identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def _multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def _difference(n, edges, t):
    """Return degrees, a common denominator and its multiple of P^t(I-P)."""
    adj = [[] for _ in range(n)]
    for i, j in edges:
        _require(0 <= i < n and 0 <= j < n and i != j and j not in adj[i], "edge")
        adj[i].append(j)
        adj[j].append(i)
    d = list(map(len, adj))
    _require(min(d) > 0 and t >= 0, "walk domain")
    scale = lcm(*d)
    step = [[scale//d[i] if j in adj[i] else 0 for j in range(n)] for i in range(n)]
    power = _identity(n)
    for _ in range(t):
        power = _multiply(power, step)
    later = _multiply(power, step)
    r = [[scale*x-y for x, y in zip(row, after)] for row, after in zip(power, later)]
    _require(all(sum(row) == 0 for row in r), "conservation")
    return d, scale**(t+1), r


def _pooled(walk, starts, m):
    """Least retained sum of squared differences divided by four times input energy."""
    d, scale, r = walk
    _require(1 <= m <= len(d) and starts, "sensor budget")
    energies = [F(0)]*len(d)
    denom = F(0)
    for x in starts:
        _require(len(x) == len(d) and sum(x) == 0 and any(x), "nonzero contrast")
        _require(all(4*di+xi >= 0 for di, xi in zip(d, x)), "starting probabilities")
        denom += sum(F(xi*xi, di) for xi, di in zip(x, d))
        for i, value in enumerate(_multiply([x], r)[0]):
            energies[i] += F(value**2, d[i])
    return sum(sorted(energies)[:m]) / (4*scale**2*denom)


def _positive_definite(matrix):
    """Sylvester's criterion with integer, fraction-free symmetric elimination."""
    n = len(matrix)
    _require(all(len(row) == n for row in matrix), "square matrix")
    _require(matrix == list(map(list, zip(*matrix))), "symmetric matrix")
    a = [row[:] for row in matrix]
    last = 1
    for i in range(n):
        diag = a[i][i]  # next leading principal determinant
        if diag <= 0:
            return False
        for j in range(i+1, n):
            for k in range(j, n):
                x = diag*a[j][k] - a[i][j]*a[i][k]
                a[j][k], rem = divmod(x, last)
                _require(rem == 0, "inexact elimination")
        last = diag
    return True


def _mask_test(walk, weights, m, bound, correction=None):
    """Test a strict quadratic upper bound for EVERY real row vector x.

    The weighted sum of output squares uses weights / 1000.
    'bound' multiplies the input metric, after multiplying output by 100.
    'correction' adds c/1000 times (7(u.x)^2/40 - (v.x)^2)/SCALE^2.
    """
    d, den, r = walk
    n = len(d)
    _require(len(weights) == n and sum(weights) == 1000*m
             and all(0 <= w <= 1000 for w in weights), "fractional mask")
    if correction is None:
        u, v, c = [0]*n, [0]*n, 0
    else:
        u, v, c = correction
    _require(len(u) == len(v) == n and c >= 0, "correction")
    # Common positive multiplier for all matrix entries.
    unit = lcm(den**2*1000*lcm(*d), 40*1000*SCALE**2, bound.denominator*lcm(*d))
    costs = [100*w*(unit//(den**2*1000*di)) for w, di in zip(weights, d)]
    bonus = c*(unit//(40*1000*SCALE**2))
    def entry(i, j):
        target = (unit*bound.numerator//(bound.denominator*d[i]) if i == j else 0)
        return (target - sum(a*b*h for a, b, h in zip(r[i], r[j], costs))
                - bonus*(7*u[i]*u[j]-40*v[i]*v[j]))
    return _positive_definite([[entry(i, j) for j in range(n)] for i in range(n)])


def _no_single_start(walk):
    """Four sector inequalities. The coverage identity is in WalkerZeta.lean."""
    plus = [a+b for a, b in zip(U, V)]
    minus = [a-b for a, b in zip(U, V)]
    directions = ((U, V), (plus, minus), (V, U), (minus, plus))
    _require(len(MASKS) == len(directions), "one mask per sector")
    for (u, v), (weights, c) in zip(directions, MASKS):
        _require(_mask_test(walk, weights, 17, F(49, 50), (u, v, c)), "sector failed")


def _block_all(walk, live, m):
    n = len(walk[0])
    _require(len(set(live)) == m, "counter count")
    w = [1000*int(i in live) for i in range(n)]
    _require(_mask_test(walk, w, m, F(1)), "blocking counters")


def fixed_starts():
    """Each pair compares t and t+1. Return exact lower bounds on squared gain."""
    _require((len(KARATE), len(FLORENCE)) == (78, 20), "data")
    fifth = _difference(34, KARATE, 5)
    early = _pooled(_difference(34, KARATE, 4), [X], 17)
    pair = _pooled(fifth, [X, Y], 17)
    florence = _pooled(_difference(15, FLORENCE, 17), [Z], 8)
    _require(early > F(6, 100)**2 and pair > F(503, 10000)**2
             and florence > F(5, 100)**2, "insufficient response")
    _no_single_start(fifth)
    _block_all(_difference(34, KARATE, 6),
               [2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 16, 17, 24, 25, 26, 28, 29], 17)
    _block_all(_difference(15, FLORENCE, 18), [0, 2, 3, 4, 7, 10, 11, 13], 8)
    return early, pair, florence


def _contrast_matrix(walk):
    """Integer congruence of the squared response shifted by the threshold."""
    d, den, r = walk
    cols = list(zip(*r))
    def entry(i, j):
        g = sum(a*b*h for a, b, h in zip(cols[i], cols[j], d))
        return 100*g - (den**2*d[i] if i == j else 0)
    return [[entry(i, j) for j in range(len(d))] for i in range(len(d))]


def _inertia(a):
    """Positive index when all leading minors are nonzero."""
    a = [row[:] for row in a]
    last = 1
    count = 0
    for i, row in enumerate(a):
        p = row[i]
        _require(p != 0, "zero pivot in this fixture")
        count += (p*last > 0)
        for j in range(i+1, len(a)):
            for k in range(j, len(a)):
                a[j][k], rem = divmod(p*a[j][k]-row[j]*row[k], last)
                _require(rem == 0, "inexact inertia elimination")
        last = p
    return count


def _moment_ok(a, d, m, need):
    """Leverage bound after scaling entry ij by 1/sqrt(d_i*d_j)."""
    unit = lcm(*d)
    h = [unit//di for di in d]
    scores = []
    for i, row in enumerate(a):
        if row[i] <= 0:
            scores.append(0)
        else:
            den = sum(x*x*v for x, v in zip(row, h))
            scores.append(10**6*row[i]**2*h[i]//den)
    return sum(sorted(scores)[:m]) > 10**6*(need-1)


def _all_at_least(a, d, m, need, moments, previous=1):
    """Prove the lower bound on every m-row principal compression.

    Return number of subsets covered and number of recursion nodes.
    If an included pivot is negative, flip the sign of the fraction-free
    numerator so the residual matrix is still a POSITIVE Schur scaling.
    """
    n = len(d)
    if need <= 0:
        return comb(n, m), 1
    _require(m >= need, "too few counters")
    if moments and _moment_ok(a, d, m, need):
        return comb(n, m), 1
    if n == m:
        _require(_inertia(a) >= need, "counterexample in a leaf")
        return 1, 1
    unit = lcm(*d)
    i = max(range(n), key=lambda k: a[k][k]*(unit//d[k]))
    if a[i][i] <= 0:
        i = max(range(n), key=lambda k: abs(a[k][k])*(unit//d[k]))
    pivot = a[i][i]
    _require(pivot != 0, "no scalar pivot in this fixture")
    rest = [j for j in range(n) if j != i]
    deg = [d[j] for j in rest]
    block = [[a[j][k] for k in rest] for j in rest]
    skipped, left = _all_at_least(block, deg, m, need, moments, previous)
    div = previous if pivot > 0 else -previous
    for j, u in enumerate(rest):
        for k in range(j, n-1):
            v = rest[k]
            value, rem = divmod(pivot*a[u][v]-a[i][u]*a[i][v], div)
            _require(rem == 0, "Schur division")
            block[j][k] = block[k][j] = value
    kept, right = _all_at_least(block, deg, m-1, need-(pivot > 0), moments, abs(pivot))
    return skipped+kept, 1+left+right


def second_step(name="karate", moments=True):
    """Verify the exact worst number of directions above 5% at t=2."""
    if name == "karate":
        n, edges = 34, KARATE
        live = [2, 3, 7, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 28, 33]
    elif name == "florence":
        n, edges = 15, FLORENCE
        live = [0, 2, 3, 6, 10, 11, 13, 14]
    else:
        raise ValueError("Unknown observation fixture")
    m = (n+1)//2
    walk = _difference(n, edges, 2)
    a = _contrast_matrix(walk)
    _require(len(set(live)) == m and min(live) >= 0 and max(live) < n, "witness")
    witness = _inertia([[a[i][j] for j in live] for i in live])
    covered, nodes = _all_at_least(a, walk[0], m, witness, moments)
    _require(covered == comb(n, m), "coverage")
    return _inertia(a), witness, covered, nodes


def main():
    early, pair, florence = fixed_starts()
    print("Guaranteed gains from the supplied starts (rounded):",
          " ".join(f"{100*sqrt(v):.4f}%" for v in (early, pair, florence)))
    for name in ("karate", "florence"):
        print(name, second_step(name))


if __name__ == "__main__":
    main()


# NetworkX is distributed with the 3-clause BSD license.
#
# ::
#
#    Copyright (c) 2004-2025, NetworkX Developers
#    Aric Hagberg <hagberg@lanl.gov>
#    Dan Schult <dschult@colgate.edu>
#    Pieter Swart <swart@lanl.gov>
#    All rights reserved.
#
#    Redistribution and use in source and binary forms, with or without
#    modification, are permitted provided that the following conditions are
#    met:
#
#      * Redistributions of source code must retain the above copyright
#        notice, this list of conditions and the following disclaimer.
#
#      * Redistributions in binary form must reproduce the above
#        copyright notice, this list of conditions and the following
#        disclaimer in the documentation and/or other materials provided
#        with the distribution.
#
#      * Neither the name of the NetworkX Developers nor the names of its
#        contributors may be used to endorse or promote products derived
#        from this software without specific prior written permission.
#
#    THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
#    "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
#    LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
#    A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
#    OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
#    SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
#    LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
#    DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
#    THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
#    (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
#    OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
