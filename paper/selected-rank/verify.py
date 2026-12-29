"""Finite, exact checks for the selected-rank note. Standard library only."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import ceil, gcd, prod


def require(condition):
    if not condition:
        raise ArithmeticError("selected-rank check failed")


def inner(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


@dataclass(frozen=True)
class Term:
    """Ordinary terms on a common label set, with no identity pass-through.

    Equality compares both exposed port sets and the set of directed arrows.
    """
    left: frozenset
    right: frozenset
    arrows: frozenset = frozenset()

    def __add__(self, other):
        return Term(self.left | other.left, self.right | other.right,
                    self.arrows | other.arrows)

    def __sub__(self, other):
        return Term(self.left - other.left, self.right - other.right,
                    self.arrows - other.arrows)

    def __mul__(self, other):
        cross = frozenset(product(self.right, other.left))
        return Term(self.left, other.right, self.arrows | other.arrows | cross)


def C(*labels):
    """The flat term exposes all the given labels on each side."""
    ports = frozenset(labels)
    return Term(ports, ports)


def errors(A, B, X):
    return (X - B) + (X - (X - A)) + (B - (A + X))


def scan_shifts(rows):
    """Scan 150-dimensional unit vectors, independently of set subtraction."""
    D = 150
    axes = [tuple(int(i == j) for i in range(D)) for j in range(D)]
    basis, covered = [], set()
    repeats, gains = [], []
    for row in rows:
        # A proposed axis projects onto the current orthonormal basis with
        # squared length either 1 (already present) or 0 (a new pivot).
        pivots = []
        for site in row:
            axis = axes[site]
            projected = sum(inner(axis, v)**2 for v in basis)
            require(projected in (0, 1))
            if projected == 0:
                pivots.append(site)
                basis.append(axis)
        A, B, X = C(*covered), C(*row), C(*pivots)
        require(X == B - A and errors(A, B, X) == C())
        covered.update(row)
        require(len(basis) == len(covered))
        repeats.append(len(row) - len(pivots))
        gains.append(len(pivots))
    require(repeats == [0, 0, 1, 2, 2] and gains == [6, 6, 5, 4, 4])

    # S is diagonal in site coordinates. Count ordered row pairs as a
    # separate check on the sum of squares of its diagonal entries.
    blocks = [set(row) for row in rows]
    diagonal = [sum(x in block for block in blocks) for x in range(D)]
    trace2 = inner(diagonal, diagonal)
    require(trace2 == sum(len(A & B) for A in blocks for B in blocks) == 40)
    require(sum(diagonal) == 30 and sum(x > 0 for x in diagonal) == len(basis) == 25)
    require(ceil(Q(sum(diagonal)**2, trace2)) == 23)

    # Compare each remaining row with the *same* first two rows.
    old = blocks[0] | blocks[1]
    overlaps = [len(old & block) for block in blocks[2:]]
    require(overlaps == [1, 2, 1] and Q(sum(overlaps), len(overlaps)) == Q(4, 3))
    require(max(len(block - old) for block in blocks[2:]) >= 5)
    print(f"Site scan: D={D}, repeated {repeats}, tr(S^2)={trace2}, "
          f"overlaps with the first two rows {overlaps}")


def sieve():
    # Compute the targets of the two proper-divisor rows before pruning.
    row2, row3 = (set(range(2*p, 13, p)) for p in (2, 3))
    require(row2 == {4, 6, 8, 10, 12} and row3 == {6, 9, 12})
    require(row3 - row2 == {9} and len(row2 | row3) - len(row2) == 1)
    print(f"Sieve through 12: row 2 retains {sorted(row2)}, "
          f"row 3 adds {sorted(row3-row2)}")

    # On bare labels + is union and - is difference. Test every X on the
    # whole frame, including candidates outside the proposed second row.
    A, B = C(*row2), C(*row3)
    roots, within = [], 0
    for bits in product((0, 1), repeat=12):
        X = {i for i, bit in enumerate(bits, 1) if bit}
        within += int(X <= row3)
        residual = (X - row3) | (X - (X - row2)) | (row3 - (row2 | X))
        bad = errors(A, B, C(*X))
        require(bad == C(*residual))
        if bad == C():
            roots.append(X)
    require(within == 8 and roots == [{9}])
    require(errors(A, B, C(6)) == C(6, 9))
    require(B - A == C(9))
    surviving = C(3) * (B - A)
    require(surviving == Term(frozenset({3}), frozenset({9}), frozenset({(3, 9)})))
    require(C(3) * C() != C() and C() * C(9) != C())
    require(C(3) * B - surviving == Term(frozenset(), frozenset({6, 12}),
                                         frozenset({(3, 6), (3, 12)})))
    print(f"Label equation: {2**12} candidates, {within} subsets of row 3, "
          f"unique root {roots[0]}")

    # Quotient by the span of row 2. Two distinct offers have the same
    # nonzero image because their difference is the covered vector e_6.
    labels = range(1, 13)
    require({i for i in labels if i != 3 and i % 3 == 0 and i % 2 != 0} == roots[0])
    offers = (tuple(int(i == 9) for i in labels),
              tuple(int(i in (6, 9)) for i in labels))
    images = [tuple(v[i-1] for i in labels if i not in row2) for v in offers]
    require(offers[0] != offers[1] and images[0] == images[1] and any(images[0]))
    print("Surviving arrow 3 -> 9, quotient rank gain of e9 and e9 + e6 = 1")

    sites = (27, 75, 123, 5, 55, 95)
    rows = [tuple((x + 30*t) % 150 for x in sites) for t in range(5)]
    scan_shifts(rows)
    shifts = [set(row) for row in rows]
    # The least prime factor is unchanged by each shift of these six sites.
    for x in sites:
        p = 3 if x in (27, 75, 123) else 5
        for t in range(5):
            y = (x + 30*t) % 150
            require(y % p == 0 and all(y % j for j in range(2, p)))
    covered, gains = set(), []
    for block in shifts:
        require(errors(C(*covered), C(*block), C(*(block - covered))) == C())
        gains.append(len(block - covered))
        covered.update(block)
    require(gains == [6, 6, 5, 4, 4])
    require(shifts[2] & (shifts[0] | shifts[1]) == {5})
    require([len(shifts[0] & block) for block in shifts] == [6, 0, 1, 1, 0])

    # Each occurrence (shift, site) has its own coordinate. Form the actual
    # columns and check their Gram entries before multiplying the diagonal.
    occurrences = [(t, x) for t, block in enumerate(shifts) for x in sorted(block)]
    columns = {x: tuple(int(y == x) for _, y in occurrences) for x in covered}
    require(len(occurrences) == 30 and len(columns) == 25)
    require(all(inner(columns[x], columns[y]) == 0
                for x in covered for y in covered if x != y))
    diagonal = [inner(v, v) for v in columns.values()]
    require(sorted(diagonal) == [1]*20 + [2]*5 and prod(diagonal) == 32)
    require(sum(c*c for c in diagonal) == 40)
    chain = C("L0") * C("L1") * C("L2")
    require(chain == Term(frozenset({"L0"}), frozenset({"L2"}),
                          frozenset({("L0", "L1"), ("L1", "L2")})))
    print(f"Five shifts: gains {gains}, {len(occurrences)} occurrences, "
          f"rank {len(columns)}, Gram determinant {prod(diagonal)}")
    return columns[27], columns[75]


def residue_correction():
    """Check each coefficient before multiplying by the prime weight."""
    a, x, x1 = 90, 5, 10
    count, example = 0, {}
    for q, N in ((3, 9), (6, 18), (5, 5)):
        top = tuple(t for t in range(1, N, q) if gcd(t, N) == 1)
        for bits in product((0, 1), repeat=len(top)):
            special = {(-t) % N for t, bit in zip(top, bits) if bit}
            A = C(*special)
            for nu in range(1, a + 1):
                # Nonunits act by the identity. Compute the original sum
                # directly over places, preserving multiplicities.
                factor = -nu if gcd(nu, N) == 1 else 1
                image = tuple((factor*t) % N for t in top)
                direct = sum(max(0, Q(a, nu) - Q(a, x if t in special else x1))
                             for t in image) / Q(a)

                # The row equation leaves the default places. Its
                # complement in the row consists of the hits.
                B = C(*image)
                default = B - A
                hits = B - default
                require(errors(A, B, default) == C() and len(B.left) == len(top))
                require(hits == (A if nu % q == 1 else C()))
                u, u1 = (max(0, Q(1, nu) - Q(1, z)) for z in (x, x1))
                require(direct == len(default.left)*u1 + len(hits.left)*u)
                correction = len(special)*(u - u1) if nu % q == 1 else 0
                require(direct == len(top)*u1 + correction)
                if (q, N) == (3, 9) and special == {2, 8} and nu in (4, 3, 2, 7):
                    require(top == (1, 4, 7))
                    example[nu] = (image, direct)
                count += 1
    require(example == {4: ((5, 2, 8), Q(1, 4)), 3: ((1, 4, 7), Q(7, 10)),
                        2: ((7, 1, 4), Q(6, 5)), 7: ((2, 8, 5), Q(3, 70))})
    values = ", ".join(str(example[nu][1]) for nu in (4, 3, 2, 7))
    print(f"Residue correction: {count} coefficients, "
          f"q=3, N=9, nu=4,3,2,7 give {values}")


def triangle(u, v):
    require(inner(u, u) == inner(v, v) == 1 and inner(u, v) == 0)

    # The expression records the two paths. Commutativity requires the
    # separate check on the three inclusion matrices below.
    diagram = C("L") * C("E'") * C("F'") + C("L") * C("F'")
    require(diagram == Term(frozenset({"L"}), frozenset({"F'"}),
                            frozenset({("L", "E'"), ("E'", "F'"), ("L", "F'")})))

    def multiply(A, B):
        return tuple(tuple(inner(row, col) for col in zip(*B, strict=True)) for row in A)

    def det(A):
        return A[0][0]*A[1][1] - A[0][1]*A[1][0]

    # Bases are columns in the (u,v) plane. Other coordinates are unchanged.
    L = ((1, 0), (0, 1))
    E = ((Q(1, 2), 0), (0, 1))
    F = ((Q(1, 2), 0), (0, Q(1, 3)))
    LE, EF, LF = ((2, 0), (0, 1)), ((1, 0), (0, 3)), ((2, 0), (0, 3))
    require(multiply(E, LE) == L and multiply(F, EF) == E and multiply(F, LF) == L)
    require(multiply(EF, LE) == LF and det(EF)*det(LE) == det(LF) == 6)

    # The separate clearing matrix acts on the two selected rows.
    Y = multiply(((Q(1, 2), 0), (Q(1, 2), Q(1, 3))), (u, v))
    clear = ((2, 0), (-3, 3))
    require(multiply(clear, Y) == (u, v) and det(clear) == det(LF))
    gram = multiply(Y, tuple(zip(*Y, strict=True)))
    require(det(gram) == Q(1, 36) and det(clear)**2 * det(gram) == 1)
    print(f"Sites 27 and 75: commuting inclusions, indices {det(LE)} * {det(EF)} "
          f"= {det(LF)}, cleared Gram determinant {det(clear)**2 * det(gram)}")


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
    triangle(*sieve())
    residue_correction()
    lattice()
    scalars()
    reserves()
