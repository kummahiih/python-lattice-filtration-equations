"""CCXVII supplement. Simultaneous Smith bases along a fixed rational flag.

Scaling the right lattice by p**(-t) probes a different sum at each cut t.
Keep the actual two bases and the metric in LocalComparison. All basis
matrices use columns, and the flag consists of coordinate prefixes.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm

from sympy import Matrix, ZZ, diag, zeros
from sympy.matrices.normalforms import smith_normal_decomp

from .advanced_examples import matmul
from .local_degrees import (LocalComparison, _diag, _gram, _index, _prefix,
                            _sum, _transport, _valuation, compare_local)
from .transformations import Lattice, LatticeMap, TransformationDiagram


def _fraction(x):
    return F(int(x.p), int(x.q))


def _rows(matrix):
    return tuple(tuple(_fraction(x) for x in row) for row in matrix.tolist())


def _smith(transport):
    """Return positive rational factors and both unimodular basis changes."""
    den = lcm(*(int(x.q) for x in transport))
    integral = den * transport
    d, u, v = smith_normal_decomp(integral, domain=ZZ)
    if (u * integral * v != d or not d.is_diagonal()
            or abs(u.det()) != 1 or abs(v.det()) != 1):
        raise ArithmeticError("Invalid Smith decomposition")
    entries = tuple(int(x) for x in d.diagonal())
    if not all(entries) or any(b % a for a, b in zip(entries, entries[1:])):
        raise ArithmeticError("Invalid Smith factors")
    signs = diag(*(1 if x > 0 else -1 for x in entries))
    return tuple(F(abs(x), den) for x in entries), u.inv(), v * signs


def _correction(h, ratio, p):
    """Solve h = a + ratio*b, returning a, over Z or Z_(p)."""
    if p is not None:
        if h.denominator % p:
            return h
        return F(0) if (h / ratio).denominator % p else None
    c, q = ratio.numerator, ratio.denominator
    if (q * h).denominator != 1:
        return None
    if q == 1:
        return h
    b = (int(q * h) * pow(c, -1, q)) % q
    return h - ratio * b


def _frame(c, blocks, p):
    """Lift quotient Smith bases using the already lifted prefix."""
    left, right = Matrix(c.left), Matrix(c.right)
    basis = zeros(left.rows)
    scales = []
    for s, e, factors, u, v in blocks:
        x = left[:, s:e] * u
        y = right[:, s:e] * v
        if y[s:, :] != x[s:, :] * diag(*factors):
            raise ArithmeticError("Quotient Smith bases disagree")
        basis[:, s:e] = x
        if s:
            prior = basis[:s, :s]
            residual = prior.inv() * (x[:s, :] - y[:s, :] * diag(*(1/d for d in factors)))
            for j, d in enumerate(factors):
                for i, old in enumerate(scales):
                    a = _correction(_fraction(residual[i, j]), old / d, p)
                    if a is None:
                        return None
                    basis[:, s+j] -= a * basis[:, i]
        scales.extend(factors)

    # In the local case verify the actual prime powers, discarding units.
    if p is not None:
        scales = [F(p)**_valuation(d, p) for d in scales]
    for old, new in ((left, basis), (right, basis * diag(*scales))):
        change = old.inv() * new
        for direction in (change, change.inv()):
            if any(x.q != 1 if p is None else x.q % p == 0 for x in direction):
                raise ArithmeticError("Frame failed two-way basis transport")
    if any(basis[s:, :s] != zeros(left.rows-s, s) for s in c.ranks[1:-1]):
        raise ArithmeticError("Frame does not respect the flag")
    return _rows(basis)


def _profile(exponents, t):
    return sum(max(0, t-x) for x in exponents)


@dataclass(frozen=True)
class AdaptedSmith:
    """A frame gives columns of the left lattice in ambient coordinates.

    Scale them by factors for the integral frame, or p**grade_exponent
    for the local frame, to obtain the corresponding right basis.
    None records a proved obstruction in the indicated coefficient ring.
    """
    comparison: LocalComparison
    exponents: tuple
    grades: tuple
    factors: tuple
    local_frame: tuple | None
    integral_frame: tuple | None

    @property
    def square_gap(self):
        return sum(x*x for x in self.exponents) - sum(x*x for g in self.grades for x in g)

    def degree_bounds(self, rank):
        """Sharp lower and upper signed p-lengths for any section of this rank."""
        n = len(self.exponents)
        if type(rank) is not int or not 0 <= rank <= n:
            raise ValueError("Expected a section rank in the ambient range")
        return -sum(self.exponents[n-rank:]), -sum(self.exponents[:rank])

    def defects(self, t):
        """Adjacent p-lengths at t by HNF, cross-checked against the Smith profiles."""
        if type(t) is not int:
            raise ValueError("Expected an integer shift")
        c = self.comparison
        if t < self.exponents[0] or t > self.exponents[-1]:
            return (0,) * len(self.grades)
        factor = F(c.prime)**(-t)
        shifted = tuple(tuple(factor*x for x in row) for row in c.right)
        previous = ()
        lengths = []
        for s, e in zip(c.ranks, c.ranks[1:]):
            current = _sum(_prefix(c.left, e), _prefix(shifted, e))
            index = _index(previous, _prefix(current, s)) if s else 1
            lengths.append(_valuation(index, c.prime))
            previous = current
        gain = _profile(self.exponents, t)
        if (gain != _valuation(_index(c.left, previous), c.prime)
                or gain != sum(lengths) + sum(_profile(g, t) for g in self.grades)):
            raise ArithmeticError("Shifted section and Smith profiles disagree")
        return tuple(lengths)

    def diagram(self):
        """For M contained in L, compare the diagonal and original inclusions."""
        c = self.comparison
        if self.integral_frame is None or c.right_indices[-1] != 1:
            raise ValueError("Need an integral adapted frame and right contained in left")
        bases = dict(A=matmul(self.integral_frame, _diag(self.factors)),
                     B=self.integral_frame, M=c.right, L=c.left)
        nodes = {k: Lattice(k, _gram(b, c.metric)) for k, b in bases.items()}
        arrows = [LatticeMap(nodes[x], nodes[y], _transport(bases[x], bases[y]))
                  for x, y in (("A", "B"), ("A", "M"), ("M", "L"), ("B", "L"))]
        diagram = TransformationDiagram(arrows)
        term = diagram.O * (diagram.C("A") * diagram.C("B", "M") * diagram.C("L")) * diagram.O
        if (not all(m.is_isometric_embedding for m in arrows)
                or not arrows[1].is_isometric_isomorphism or not arrows[3].is_isometric_isomorphism
                or arrows[0].matrix != _diag(self.factors) or not diagram.check_commutes(term)):
            raise ArithmeticError("Invalid adapted inclusion square")
        return diagram, term


def adapted_smith(gram, left, right, prime, ranks):
    """Compare global and graded local exponents and construct both frames.

    Same exact input contract as compare_local. The integral test uses
    rational Smith factors, without factoring away from the given prime.
    For small lattices only. No enumeration of the range of exponents.
    """
    c = compare_local(gram, left, right, prime, ranks)
    transport = Matrix(c.left).inv() * Matrix(c.right)
    full, _, _ = _smith(transport)
    exponents = tuple(_valuation(x, prime) for x in full)
    blocks = [(s, e, *_smith(transport[s:e, s:e])) for s, e in zip(c.ranks, c.ranks[1:])]
    grades = tuple(tuple(_valuation(x, prime) for x in block[2]) for block in blocks)
    factors = tuple(x for block in blocks for x in block[2])
    if tuple(-sum(g) for g in grades) != c.graded or sum(exponents) != -c.cumulative[-1]:
        raise ArithmeticError("Smith exponents disagree with the degree ledger")
    result = AdaptedSmith(c, exponents, grades, factors, _frame(c, blocks, prime),
                          _frame(c, blocks, None))
    flat = tuple(x for g in grades for x in g)
    cuts = {t: result.defects(t) for t in set(flat)}
    lifts = all(cuts[t][i] == 0 for i, g in enumerate(grades) for t in g)
    split = result.local_frame is not None
    if (result.square_gap < 0 or result.square_gap % 2
            or split != (result.square_gap == 0) or split != lifts
            or split != (tuple(sorted(flat)) == exponents)
            or (result.integral_frame is not None and not split)
            or (c.one_prime and split != (result.integral_frame is not None))):
        raise ArithmeticError("Inconsistent adaptation certificates")
    return result


def main():
    for k in range(4):
        case = adapted_smith(((2, 0), (0, 7)), ((1, 0), (0, 1)),
                             ((4, k), (0, 2)), 2, (0, 1, 2))
        ranks = tuple(map(len, case.comparison.canonical_flags()[1]))
        print(k, case.exponents, case.defects(1), case.square_gap, ranks)
        if case.integral_frame is not None:
            diagram, term = case.diagram()
            print(term, diagram.prove_paths(("A", "B", "L"), ("A", "M", "L")).verify(diagram))


if __name__ == "__main__":
    main()
