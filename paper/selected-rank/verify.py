"""Finite, exact checks for the selected-rank note. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import ceil


def require(condition):
    if not condition:
        raise ArithmeticError("selected-rank check failed")


def lattice():
    # Compute the order of the image in (Z/6Z)^3 by enumeration.
    a, b = (3, 0, 0), (3, 2, 0)
    classes = {tuple((i*x + j*y) % 6 for x, y in zip(a, b))
               for i, j in product(range(6), repeat=2)}
    def dot(v, w):
        return Q(sum(x*y for x, y in zip(v, w)), 36)
    det = dot(a, a)*dot(b, b) - dot(a, b)**2
    index = len(classes)
    require(index**2 * det == 1 and index * det < 1)
    print(f"Plane in Z^3: I={index}, Gram determinant={det}, corrected={index**2*det}")


def scalars():
    # Parameterize feasible triples by the three nonnegative slacks.
    seen = sharp = 0
    E, A = Q(2, 5), Q(-3, 7)
    for D in range(1, 13):
        for M in range(1, D+1):
            d = D-M
            for K, delta, W, full, short in product(
                    (-2, 0, 3), (Q(0), Q(1, 3)), range(3), range(3), range(3)):
                V = W - 2*delta
                H = A + Q(W + d*K - full, D)
                r = H + E - (V + short)/M
                require(V <= M*(H-r+E) and D*(H-A) <= W+d*K and W >= 0)
                bound = E+A+2*delta/M+Q(d*K, D)
                gap = bound-r
                require(gap == Q(short, M)+Q(full, D)+Q(d*W, D*M) >= 0)
                require((gap == 0) == (short == full == d*W == 0))
                sharp += gap == 0
                seen += 1
            if d:
                H, r = -Q(M, d), Q(1)
                require(D*H == M*(H-r) < 0 and r > 0)  # E=A=delta=K=0
    print(f"Scalar data: {seen} cases, {sharp} equalities")
    print("Counterexamples without the floor: all 1 <= M < D <= 12")


def reserves():
    # Dynamic programming over integer deficits, allowing a different integer
    # n at each step. For each gain g, n=floor(2Dg/(t-s)) is the largest
    # possible cost when E0=1. Check all terminal ranks, including overshoots.
    steps = stops = 0
    for D in range(2, 27):
        for s in (Q(1, 3), Q(D, 9), Q(D, 4)):
            for h in (2*s, Q(D, 2), Q(2*D, 3)):
                R = [Q(0)]
                for t in range(1, D+1):
                    R.append(R[-1]+2*D/max(h-s, t-s))
                worst = {D: 0}
                for t in range(D, int(h), -1):
                    for g in range(1, t+1):
                        n = (2*D*g)//(t-s)
                        require(n > 0 and ceil(n*(t-s)/(2*D)) == g)
                        cost = worst[t]+n
                        worst[t-g] = max(worst.get(t-g, 0), cost)
                        require(cost+R[t-g] <= R[D])
                        steps += 1
                for d in range(int(h)+1):
                    require(D*worst[d] <= (D-d)*R[D])
                    stops += 1
    print(f"Variable-size blocks: {steps} transitions, {stops} terminal checks")


if __name__ == "__main__":
    lattice()
    scalars()
    reserves()
