"""Reproduce the finite results of the divisibility-walk paper.

Run with Python 3.10+ and no arguments. Standard library only, no network,
no files written. The six records are static transcription checks. The
general theorems are proved in the manuscript.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm


# N, total pair weight, sum of squared divisor counts, two biases,
# covariance, covariance times total weight / divisor moment.
# Final four columns are rounded to the nearest millionth.
TABLE = (
    (12, 258, 123, 180233, 125323, 57193, 119966),
    (100, 18648, 3046, 89768, 65744, 32521, 199095),
    (1000, 1720474, 75083, 29105, 24039, 13295, 304635),
    (10000, 166206398, 1504136, 6537, 5693, 3343, 369347),
    (100000, 16480743392, 26324772, 1193, 1066, 640, 400822),
    (1000000, 1645447662100, 421094344, 194, 177, 107, 418300),
)


def check(actual, expected, label):
    if actual != expected:
        raise ArithmeticError(f"{label} gave {actual}, expected {expected}")


def divisors(bound):
    tau = [0]*(bound+1)
    for step in range(1, bound+1):
        for j in range(step, bound+1, step):
            tau[j] += 1
    return tau


def explicit(n, tau):
    """Build the adjacency by pair tests and use independent arc products."""
    labels = range(1, n+1)
    arcs = {(i, j) for i in labels for j in labels if i != j and (not i % j or not j % i)}
    stars = {(i, j) for i in labels for j in range(2*i, n+1, i)}
    check(stars | {(j, i) for i, j in stars}, arcs, "oriented stars")
    sets = {i: set(range(i, n+1, i)) for i in labels}
    check({(i, j) for i in labels for j in labels if sets[j] < sets[i]}, stars,
          "filter inclusions")
    for a, b in product(labels, repeat=2):
        check(sets[a] & sets[b], set(range(lcm(a, b), n+1, lcm(a, b))), "meet")
    d = {i: sum(a == i for a, _ in arcs) for i in labels}
    for i in labels:
        check(d[i], n//i+tau[i]-2, "degree")
        # k and zeta(k) cancel in the normalized profile comparison.
        check(i*d[i]-d[1], i*(tau[i]-2)-n % i+1, "residue comparison")
        check((i*(tau[i]-2)+1-(i*d[i]-d[1])) % i, n % i, "residue recovery")
        check(sum(F(d[j], len(arcs))*F(1, d[j]) for j in labels if (j, i) in arcs),
              F(d[i], len(arcs)), "stationarity")
    for k in (1, 2, 3):
        counts = dict.fromkeys(labels, 0)
        if k <= 2 or n <= 12:
            for row in product(arcs, repeat=k):
                i = row[0][0]
                if all(tail == i for tail, _ in row):
                    counts[i] += 1
        else:
            for i in labels:
                neighbors = [b for a, b in arcs if a == i]
                counts[i] = sum(1 for _ in product(neighbors, repeat=k))
        check(counts, {i: d[i]**k for i in labels}, "ordered tuples")
        for m in labels:
            by_block = sum(r**k * sum(d[i] == r for i in sets[m]) for r in set(d.values()))
            check(by_block, sum(counts[i] for i in sets[m]), "filtered mass")
    w = {i: d[i]**2 for i in labels}
    v = {i: n*n//(i*i)+tau[i]**2 for i in labels}
    error = sum(abs(w[i]-v[i]) for i in labels)
    triples = sum(n//i*tau[i] for i in labels)
    exponent = (n-1).bit_length()
    bound = 2*n*((exponent+1)**2+1)
    check(error <= 2*triples+2*n <= bound, True, "finite error bound")
    total, model = sum(w.values()), sum(v.values())
    # The set of all positive differences attains the largest event discrepancy.
    maximum = sum(max(0, model*w[i]-total*v[i]) for i in labels)
    check(maximum <= model*error, True, "normalized event bound")
    if n == 3:
        weights = [d[i]**2 for i in labels]
        check(-F(weights[1]*weights[2], sum(weights)**2), F(-1, 36),
              "disjoint divisibility events at three")
    if n == 12:
        check(tuple(d.values()), (11, 6, 4, 4, 2, 4, 1, 3, 2, 3, 1, 5), "label table")
        check(len(arcs), 46, "oriented edge count")
        check(tuple(sum(d[i]**2 for i in sets[m]) for m in (1, 2, 3, 6)),
              (258, 111, 61, 41), "pair counts")
    if n >= 4:
        check(4*d[4] >= n+1, True, "positive gap at four")
    for k in (3, 4, 7):
        check(2**k*d[2]**k-d[1]**k, 0 if n % 2 else n**k-(n-1)**k, "parity gap")


def local_factors(tau):
    """Check the prime-power convolution used to extract the second term."""
    for p in (2, 3, 5, 7, 11):
        y = F(1, p)
        check(1-(1-y)**3/(1+y)-y*y, F(4*(p-1), p*(p+1)), "local excess")
        if p in (2, 3):
            check(y*(1-y)**2*(4+2*y)/(1+y)**2, F(5 if p == 2 else 7, 18),
                  "coefficient of minus log p in the derivative")
        for n in range(1, 4097):
            j, power, total = 1, p, 0
            while n % power == 0:
                coeff = 4 if j == 1 else (-7 if j == 2 else 8*(-1)**(j-1))
                total += coeff*tau[n//power]**2
                j, power = j+1, power*p
            check(total, int(n % p == 0)*tau[n]**2, "local convolution")
            linear = (2*tau[n//p] if n % p == 0 else 0)
            if n % (p*p) == 0:
                linear -= tau[n//(p*p)]
            check(linear, int(n % p == 0)*tau[n], "linear convolution")


def residue_profiles(tau):
    """Finite version of the centered profile and its inverse, using rationals."""
    for n in (12, 35, 101):
        labels = range(1, n+1)
        for k in (3, 5):
            base = [F(1, i**k) for i in labels]
            f = [k*F(i*(tau[i]-2)-n % i, i**k) for i in labels]
            z, total = sum(base), sum(f)
            g = [(fi-bi*total/z)/z for fi, bi in zip(f, base)]
            check(sum(g), 0, "centered finite profile")
            for i in labels:
                extracted = i*(tau[i]-2)+1-(i**k*g[i-1]-g[0])*z/k
                check(extracted, n % i, "finite profile inverse")
        m = lcm(*range(1, 13))
        for i in range(1, 13):
            check((m+n % m) % i, n % i, "compatible cutoff")


def record(n, tau):
    """Integer sums, with no truncation of the graph or its probabilities."""
    total = moment = two = three = six = 0
    for i in range(1, n+1):
        w = (n//i+tau[i]-2)**2
        total += w
        moment += tau[i]**2
        if not i % 2:
            two += w
        if not i % 3:
            three += w
        if not i % 6:
            six += w
    b = F(two, total)-F(1, 4)
    c = F(three, total)-F(1, 9)
    cov = F(six*total-two*three, total**2)
    if n == 12:
        check(cov, F(423, 7396), "covariance at twelve")
    rounded = tuple(round(v*10**6) for v in (b, c, cov, cov*total/moment))
    return (n, total, moment, *rounded)


def million_label_error(tau):
    """Reproduce the finite guarantee and its extremal event in Section 2A."""
    n = 10**6
    labels = range(1, n+1)
    total = model = triples = 0
    for i in labels:
        total += (n//i+tau[i]-2)**2
        model += n*n//(i*i)+tau[i]**2
        triples += n//i*tau[i]
    check((total, model, triples), (1645447662100, 1645353700974, 106030594),
          "finite totals")
    positive = sum(max(0, model*(n//i+tau[i]-2)**2-total*(n*n//(i*i)+tau[i]**2))
                   for i in labels)
    check(positive, 177868774432896829644, "extremal discrepancy")
    actual = F(positive, total*model)
    guarantee = F(2*triples+2*n, total)
    check(actual <= guarantee < F(131, 10**6), True, "parts per million bound")
    check(round(actual*10**8), 6570, "hundredths of a part per million")
    print("At one million labels the maximum event error is 65.70 ppm, below 131 ppm.")


def main():
    tau = divisors(10**6)
    for n in range(2, 33):
        explicit(n, tau)
    print("Checked the arc and filter constructions for N = 2 through 32.")
    local_factors(tau)
    print("Checked the prime-power identity at five primes for labels 1 through 4096.")
    residue_profiles(tau)
    print("Checked centered finite profiles and recovered the cutoff residues.")
    million_label_error(tau)
    print("N W T 10^6*B2 10^6*B3 10^6*Cov 10^6*Cov*W/T")
    for expected in TABLE:
        row = record(expected[0], tau)
        check(row, expected, "numerical table")
        print(*row)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
