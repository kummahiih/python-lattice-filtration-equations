"""CXCV. Exact canonical flags of the dyadic sieve jump lattice.

Signal coordinates are J_0,...,J_{d-1},F, with F the negative constant.
The class coordinates are min(v_2(k), d). See doc/root-tower.md.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import prod

from .filtration import Stage, canonical_filtration
from .probability_root import ranks
from .transformations import Lattice, LatticeMap


def window_weights(X, T, d):
    """Count classes on X < kn < 2X without storing the event set.

    For each k count odd n >= 3 in the intersection with n*T >= X.
    The final class must occur. Missing levels are not regularized.
    """
    if (type(X) is not int or X < 4 or type(T) not in (int, F) or T < 2
            or type(d) is not int or d < 1):
        raise ValueError("use integer X >= 4, integer or Fraction T >= 2, integer d >= 1")
    low = max(3, -(-X // T))
    low += 1 - low % 2
    last = (2*X - 1) // low
    if d >= last.bit_length():
        raise ValueError("no event in the final class")
    weights = [0] * (d+1)
    for k in range(1, last+1):
        hi = (2*X - 1) // k
        below = max(low-1, X // k)
        level = min(d, (k & -k).bit_length() - 1)
        weights[level] += (hi+1)//2 - (below+1)//2
    if not weights[-1]:
        raise ValueError("no event in the final class")
    return tuple(weights)


@dataclass(frozen=True)
class RootTower:
    weights: tuple[int, ...]
    inclusion: LatticeMap
    stages: tuple[Stage, ...]
    saturated_stages: tuple[Stage, ...]
    stop: int
    exit_kind: str
    effective: tuple[F, ...]  # r_1,...,r_d, including hypothetical projections

    @property
    def ratio(self):
        """The final pair survives in the canonical flag iff this is <= 4."""
        return self.weights[0] / self.effective[0]


def _flag(blocks):
    """Combine equal normalized covolumes and return ordinary Stage objects."""
    merged = []
    for vectors, det in blocks:
        if merged:
            prev, old = merged[-1]
            a, b = old**len(vectors), det**len(prev)
            if a > b:
                raise ArithmeticError("unordered quotient volumes")
            if a == b:
                merged[-1] = (prev + vectors, old*det)
                continue
        merged.append((vectors, det))
    stages = [Stage((), 1, None, 0)]
    for vectors, det in merged:
        before = stages[-1]
        volume2 = before.det_squared * det
        if volume2.denominator != 1:
            raise ArithmeticError("nonintegral stage determinant")
        stages.append(Stage(before.basis + vectors, int(volume2), det, len(vectors)))
    return tuple(stages)


def weighted_tower(weights):
    """Build the class embedding and actual flag for positive integer weights.

    Each weight must dominate the sum of all later weights. The recursion
    concerns this congruence family only, not arbitrary integral Gram matrices.
    """
    w = tuple(weights)
    d = len(w)-1
    if d < 1 or any(type(x) is not int or x <= 0 for x in w):
        raise ValueError("at least two positive integer weights are required")
    tail = w[d]
    r = [F(x) for x in w]
    for j in range(d-1, -1, -1):
        if w[j] < tail:
            raise ValueError("weight smaller than its tail")
        tail += w[j]
        r[j] = 4*w[j]*r[j+1] / (w[j]+r[j+1])
    ids = range(d+1)
    matrix = tuple(tuple(-1 if j < i else int(j == i) for j in range(d)) + (-1,)
                   for i in ids)
    diag = tuple(tuple(w[i] if i == j else 0 for j in ids) for i in ids)
    gram = tuple(tuple(sum(w[k]*matrix[k][i]*matrix[k][j] for k in ids)
                       for j in ids) for i in ids)
    inclusion = LatticeMap(Lattice("dyadic jumps", gram), Lattice("valuation classes", diag),
                           matrix)
    if not inclusion.is_isometric_embedding:
        raise ArithmeticError("inconsistent class metric")
    unit = tuple(tuple(int(i == j) for j in ids) for i in ids)
    blocks = []
    for p in range(d, 0, -1):
        a, b = w[p-1], r[p]
        length, axis = a+b, 4**p*b
        det = a*axis
        if length**2 < det:
            blocks.append(((unit[p-1],), length))
            continue
        # -F - sum_{j<p} 2^j J_j equals 2^p on the remaining tail.
        lift = tuple(-(2**j) if j < p else 0 for j in range(d)) + (-1,)
        if axis < a:
            kind = "axis"
            blocks.append(((lift,), axis))
            blocks.append(((unit[p-1],), F(a)))
        else:
            kind = "pair"
            blocks.append(((unit[p-1], lift), det))
        blocks.extend(((unit[j],), F(w[j])) for j in range(p-2, -1, -1))
        break
    else:
        raise ArithmeticError("the last contrast cannot be strictly shorter")
    stages = _flag(blocks)
    if stages[-1].det_squared != 4**d * prod(w):
        raise ArithmeticError("wrong volume for the dyadic congruence")
    return RootTower(w, inclusion, stages, canonical_filtration(diag),
                     p, kind, tuple(r[1:]))


def root_tower(X, T, d):
    """Compute the tower at depth d from a finite sieve window."""
    return weighted_tower(window_weights(X, T, d))


def main():
    for X, T, d in ((24, 8, 3), (23, F(23, 11), 2), (63, F(63, 31), 2),
                    (71, F(71, 35), 2)):
        t = root_tower(X, T, d)
        print(f"X={X} T={T} d={d} weights={t.weights} ratio={t.ratio} "
              f"stop={t.stop} {t.exit_kind} ranks={ranks(t.stages)} "
              f"saturated={ranks(t.saturated_stages)}")


if __name__ == "__main__":
    main()
