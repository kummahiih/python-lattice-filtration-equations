"""CXCVI — exact finite dyadic-scale controls and exploratory Mellin replay.

Independent standard-library arithmetic: no sieve-package or Lean dependency.
Window X < kn < 2X, n odd >= 3, n*T >= X, as in CXCV.
Complex calculations are floating point; exact integer/Fraction controls are
separate. No zero search or assertion about the location of zeta zeros.
"""
from cmath import exp
from fractions import Fraction
from ._rational import native_rational
from math import fsum, isqrt, log, pi


def bit(m, j):
    return (m >> j) & 1


def direct_jumps(k, depth):
    """Signed digit differences at the step k-1 -> k."""
    return tuple(bit(k, j) - bit(k-1, j) for j in range(depth))


def period_gram(depth):
    """Full-cycle Gram of jumps J_0,...,J_(d-1),F, via enumeration."""
    if not 1 <= depth <= 16:
        raise ValueError("use depth from 1 through 16 for exhaustive control")
    size = depth+1
    gram = [[0]*size for _ in range(size)]
    for k in range(1, (1 << depth)+1):
        row = direct_jumps(k, depth) + (-1,)
        for i in range(size):
            for j in range(i, size):
                gram[i][j] += row[i]*row[j]
    return tuple(tuple(gram[min(i, j)][max(i, j)] for j in range(size))
                 for i in range(size))


def _low(X, T):
    T = native_rational(T)
    if type(X) is not int or X < 4 or type(T) not in (int, Fraction) or T < 2:
        raise ValueError("use integer X >= 4 and integer or Fraction T >= 2")
    n = max(3, -(-X // T))
    return n + 1 - n % 2


def row_energies(X, T, depth):
    """Count events divisible by 2^j in each row, for j=0,...,depth."""
    if type(depth) is not int or depth < 0:
        raise ValueError("nonnegative integer depth required")
    counts = [0]*(depth+1)
    for n in range(_low(X, T), 2*X, 2):
        for j in range(depth+1):
            q = n << j
            counts[j] += (2*X-1)//q - X//q
    return tuple(counts)


def cofactor_classes(X, T, depth):
    """Independent enumeration by cofactor using the strict endpoints."""
    if type(depth) is not int or depth < 0:
        raise ValueError("nonnegative integer depth required")
    low = _low(X, T)
    w = [0]*(depth+1)
    for k in range(1, (2*X-1)//low+1):
        first = max(low, X//k+1)
        first += 1-first % 2
        last = (2*X-1)//k
        count = max(0, (last-first)//2+1)
        i = min(depth, (k & -k).bit_length()-1)
        w[i] += count
    return tuple(w)


def brute_energies(X, T, depth):
    """Literal event-by-event digit differences, small windows only."""
    low = _low(X, T)
    counts = [0]*(depth+1)
    for n in range(low, 2*X, 2):
        for k in range(X//n+1, (2*X-1)//n+1):
            for j, jump in enumerate(direct_jumps(k, depth+1)):
                counts[j] += jump*jump
    return tuple(counts)


def parity_ratio(weights):
    """Hypothetical quotient ratio, independently via unrolled reciprocal."""
    d = len(weights)-1
    if d < 1 or any(w <= 0 for w in weights):
        raise ValueError("positive full-rank weights required")
    return sum((Fraction(weights[0], 4**j*weights[j]) for j in range(1, d)),
               Fraction(weights[0], 4**(d-1)*weights[d]))


def refinement_gain(w0, a, b, depth):
    if min(w0, a, b) <= 0 or depth < 1:
        raise ValueError("positive split and depth required")
    return Fraction(w0*(a-b)**2, 4**depth*a*b*(a+b))


def walsh_sums(depth):
    """Unnormalized Walsh transform of uniform nonzero-word support."""
    if not 1 <= depth <= 16:
        raise ValueError("use depth from 1 through 16")
    values = [0] + [1]*((1 << depth)-1)
    step = 1
    while step < len(values):
        for offset in range(0, len(values), 2*step):
            for i in range(offset, offset+step):
                a, b = values[i], values[i+step]
                values[i], values[i+step] = a+b, a-b
        step *= 2
    return tuple(values)


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def walker_probabilities(N, n):
    """Literal undirected divisibility graph -> oriented eligible arrivals.

    Return the degree sum and exact joint probabilities for the two
    stationary walkers. No closed formula for degrees or origin counts.
    """
    if not (N >= n >= 3 and n % 2):
        raise ValueError("live odd arrival required")
    undirected = [(a, b) for a in range(1, N+1)
                  for b in range(a+1, N+1) if b % a == 0]
    edges = [(u, v) for a, b in undirected for u, v in ((a, b), (b, a))]
    incoming = [u for u, v in edges if v == n and (u == 1 or u > n)]
    R = sum(u % 2 for u in incoming)
    D = len(incoming)-R
    L = len(edges)
    return L, Fraction(R*R, L*L), Fraction(D*D, L*L)


def _complex_sum(values):
    real, imag = [], []
    for z in values:
        real.append(z.real)
        imag.append(z.imag)
    return complex(fsum(real), fsum(imag))


def histogram_power(N, sigma, t):
    """Finite cell formula for Fourier(p_N**sigma), 0 < sigma < 1."""
    if N < 3 or not 0 < sigma < 1:
        raise ValueError("N >= 3, 0 < sigma < 1 required")
    s = complex(sigma, t)
    cells = tuple(n for n in range(3, N+1, 2) if (N//n) % 2)
    mass = 2*len(cells)/N
    signal = _complex_sum(exp(s*log((n+1)/N))-exp(s*log((n-1)/N))
                          for n in cells)
    return signal/(s*mass**sigma)


def paired_mellin(sigma, t, pairs):
    """Independent paired-interval Mellin quadrature of b, not zeta code.

    Absolute tail <= (2*pairs+1)**(-sigma)/sigma, before normalization.
    That bound is analytic; this implementation is floating point.
    """
    if sigma <= 0 or pairs < 1:
        raise ValueError("positive sigma and pair count required")
    s = complex(sigma, t)
    return _complex_sum(exp(-s*log(2*j-1))-exp(-s*log(2*j))
                        for j in range(1, pairs+1))/s


def four_cell_defect(values):
    """Common annihilator with coefficients +1,-1,-1,+1."""
    a, b, c, d = values
    return a-b-c+d


def dyadic_cell_control(j, u):
    """Exact fractional/bit values on four cells at rational 0<u<1."""
    if j < 0 or not 0 < u < 1:
        raise ValueError("nonnegative j and 0<u<1 required")
    x = tuple(Fraction(k+u, 1 << j) for k in range(4))
    integer = tuple(v.numerator//v.denominator for v in x)
    return (four_cell_defect(tuple(v-m for v, m in zip(x, integer))),
            four_cell_defect(tuple(m % 2 for m in integer)))


def scale_polynomial(z):
    return 6+17*z+12*z*z


def control_ordinates():
    """Both exact roots in the dilation variable z give off-line zeros."""
    return tuple((log(1/r)/log(2), pi/log(2)) for r in (3/4, 2/3))


def indicator_control_ordinate():
    """Bisection for 1-r-r**3=0, binary indicator control."""
    a, b = 0.5, 1.0
    for _ in range(50):
        r = (a+b)/2
        if r+r**3 < 1:
            a = r
        else:
            b = r
    return -log((a+b)/2)/log(2), pi/log(2)


def main():
    print("CXCVI — separate finite energies from coherent Mellin cancellation")
    print("Window X, T: E_0, E_1, E_2, E_3; ratios")
    for X, T in ((24, 8), (256, 32), (4096, 256), (65536, 4096),
                 (262144, 16384)):
        E = row_energies(X, T, 3)
        w = cofactor_classes(X, T, 3)
        if E != tuple(sum(w[j:]) for j in range(4)):
            raise ArithmeticError("independent window counts disagree")
        print(X, T, E, tuple(round(E[j+1]/E[j], 6) for j in range(3)))
    print("Growing digit at X=T=2**q: q, j=q//2, bulk ratio; frontier j=q-2")
    for q in (6, 10, 14, 18):
        w = cofactor_classes(1 << q, 1 << q, q)
        E = tuple(sum(w[j:]) for j in range(q+1))
        j = q//2
        print(q, j, f"{E[j+1]/E[j]:.6f}", Fraction(E[q-1], E[q-2]))
    print("Depth, reset length, prime?, full-cycle energy ratio, Walsh tail")
    for d in (2, 3, 4, 5, 6, 7, 8, 11, 13):
        gram = period_gram(d)
        w = walsh_sums(d)
        m = (1 << d)-1
        if w != (m,) + (-1,)*m:
            raise ArithmeticError("Walsh formula failed")
        print(d, m, prime(m), Fraction(gram[1][1], gram[0][0]),
              Fraction(1, m*(m+1)))
    print("Refinement controls:")
    for X, T, d in ((25, 9, 3), (23, Fraction(23, 11), 1)):
        before = cofactor_classes(X, T, d)
        after = cofactor_classes(X, T, d+1)
        gain = parity_ratio(after)-parity_ratio(before)
        if gain != refinement_gain(before[0], *after[-2:], d):
            raise ArithmeticError("refinement gain mismatch")
        print(X, T, before, after, parity_ratio(before), parity_ratio(after), gain)
    print("Mellin histogram |Fourier(p_N**sigma)|; t=14.134725141734695")
    t = 14.134725141734695
    for sigma in (0.4, 0.5, 0.6):
        vals = [abs(histogram_power(N, sigma, t)) for N in (1200, 12000, 120000)]
        reference = abs(paired_mellin(sigma, t, 120000)/log(2)**sigma)
        print(f"{sigma:.1f}", *(f"{v:.8f}" for v in vals), f"paired={reference:.8f}")
    print("Four-cell defects, dyadic fractional part/bit:",
          dyadic_cell_control(3, Fraction(2, 5)),
          "target:", four_cell_defect((0, 1, 1, 1)))
    print("Off-line polynomial controls (floating-point residuals):")
    for sigma, t in control_ordinates():
        z = exp(-complex(sigma, t)*log(2))
        print(f"sigma={sigma:.9f} t={t:.9f} residual={abs(scale_polynomial(z)):.3g}")
    sigma, t = indicator_control_ordinate()
    z = exp(-complex(sigma, t)*log(2))
    print(f"binary indicator sigma={sigma:.9f} residual={abs(1+z+z**3):.3g}")


if __name__ == "__main__":
    main()
