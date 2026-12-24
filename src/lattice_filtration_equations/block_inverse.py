"""DSP V. Effective inverse of all-prefix external integrality tests.

Polynomial matrices are tuples of coefficient matrices in increasing
degree. All lattice bases have columns in chronological block order.
See doc/block-inverse.md for the two different stopping certificates.
"""
from dataclasses import dataclass
from functools import cached_property
from math import lcm

from sympy import ImmutableMatrix, Matrix, Poly, Symbol, ZZ, eye, factorint, zeros
from sympy.matrices.normalforms import hermite_normal_form

from .block_characters import (
    _blocks, _delay_chart, _fraction, _matrix, acceptance_lattice,
    block_convolution, block_width, terminal_bank,
)
from .block_equations import StateEquation, from_right_fraction


def _hnf(a):
    # Rebuild after exact rational cancellation so the domain is ZZ.
    if not all(x.is_Integer for x in a):
        raise ArithmeticError("nonintegral lattice generators")
    return hermite_normal_form(Matrix(a.rows, a.cols, list(a)))


def _eliminate(a):
    """Integer kernel and lifts of a column basis of the image.

    Upper column HNF on the graph of a. Bottom pivots give the image,
    remaining columns the complete kernel, including every integral lift.
    """
    graph = _hnf(eye(a.cols).col_join(a))
    q = a.cols - sum(any(graph[a.cols:, j]) for j in range(a.cols))
    return graph[:a.cols, :q], graph[:a.cols, q:], graph[a.cols:, q:]


def _relation(a, b):
    s, m = a[0].shape
    return tuple((a[i] if i < len(a) else zeros(s, m)).row_join(
        -b[i]*eye(s) if i < len(b) else zeros(s)) for i in range(max(len(a), len(b))))


def fir_test_horizon(inputs: int, max_lag: int, denominator: int) -> int:
    """Sharp worst-case first-image stabilization horizon for FIR taps.

    Tap denominators must divide the supplied positive integer. At this
    horizon equality of acceptance lattices decides all-length equality
    within the given class, even with different numbers of outputs.
    """
    if (type(inputs) is not int or inputs < 1 or type(max_lag) is not int
            or max_lag < 0 or type(denominator) is not int or denominator < 1):
        raise ValueError("need positive input width and denominator, nonnegative lag")
    return 1 + inputs*max_lag*max(factorint(denominator).values(), default=0)


def _advance(coefficients, residuals, s):
    """Append one relation block. Return admissible choices and their tails."""
    candidates = residuals.col_join(zeros(s, residuals.cols)).row_join(coefficients)
    choices, _, _ = _eliminate(candidates[:s, :])
    return choices, candidates[s:, :]*choices


def residual_chain(numerators, denominator) -> tuple[ImmutableMatrix, ...]:
    """Basis at time 0 through the first repeated residual group, inclusive.

    Columns store the unconsumed coefficients of A x - b y. At each step
    kill just the next coefficient, then drop it. The transition has fixed
    ambient dimension even when a denominator or a channel is redundant.
    """
    a, b = _fraction(numerators, denominator)
    s = a[0].rows
    coefficients = Matrix.vstack(*_relation(a, b))
    basis = zeros(coefficients.rows-s, 0)
    chain = [basis.as_immutable()]
    while True:
        _, tails = _advance(coefficients, basis, s)
        basis = _hnf(tails)
        chain.append(basis.as_immutable())
        if chain[-1] == chain[-2]:
            return tuple(chain)


def _witness(a, b, cutoff):
    """Carry one word per generator of the joint (input head, residual) image."""
    s, m = a[0].shape
    coefficients = Matrix.vstack(*_relation(a, b))
    residuals = zeros(coefficients.rows-s, 0)
    words = zeros(0, 0)
    for _ in range(cutoff+1):
        choices, tails = _advance(coefficients, residuals, s)
        prefixes = words*choices[:residuals.cols, :]
        candidates = prefixes.col_join(choices[residuals.cols:, :])
        # Two histories with the same head and residual can be exchanged
        # before any suffix. HNF dimensions stay bounded as the lifts grow.
        _, lifts, image = _eliminate(candidates[:m, :].col_join(tails))
        words = candidates*lifts
        residuals = image[m:, :]
    # Column HNF places the zero-residual generators first. At the
    # certified cutoff splicing guarantees m independent such heads.
    pairs = words[:, :m]
    if pairs.cols != m or any(residuals[:, :m]) or not pairs[:m, :].det():
        raise ArithmeticError("incomplete polynomial witness")
    return tuple(pairs[i:i+m, :].as_immutable() for i in range(0, pairs.rows, s+m))


def _stack(p, n):
    """First n coefficients, vertically stacked, padded with zero."""
    return Matrix.vstack(*p[:n], zeros(max(0, n-len(p))*p[0].rows, p[0].cols))


def _as_poly(p, t):
    return sum((c*t**i for i, c in enumerate(p)), zeros(*p[0].shape))


def _integral_coordinates(left, right):
    """Is left(t)^(-1) right(t) an integer power series matrix?"""
    t = Symbol("t")
    a = _as_poly(left, t)
    d = Poly(a.det(), t, domain=ZZ)
    for entry in a.adjugate()*_as_poly(right, t):
        numerator = Poly(entry, t, domain=ZZ)
        if abs(d.exquo(d.gcd(numerator)).nth(0)) != 1:
            return False
    return True


def presentation(equation: StateEquation):
    """Clear the characteristic recurrence. No minimality is required."""
    r, m = equation.registers, equation.B.cols
    b = equation.A.charpoly().all_coeffs()  # det(I - t A), increasing delay
    h = equation.observation(r+1)[:, :m]
    products = block_convolution((eye(equation.C.rows)*c for c in b), r+1)*h
    scale = lcm(*(int(x.q) for x in [*b, *products]))
    s = equation.C.rows
    return (tuple((scale*products[i:i+s, :]).as_immutable()
                  for i in range(0, products.rows, s)), tuple(int(scale*x) for x in b))


@dataclass(frozen=True)
class BlockBehavior:
    """An extension specified by a square polynomial P and one boundary.

    The constant columns are the promised first projection at every
    strictly longer horizon. Different witnesses may define the same
    behavior. Use contained_in or equivalent for semantic comparison.
    """
    polynomial: tuple[ImmutableMatrix, ...]
    boundary: ImmutableMatrix

    def __post_init__(self):
        blocks = _blocks(self.polynomial, integral=True)
        if not blocks[0].is_square or not blocks[0].det():
            raise ValueError("expected nonsingular square constant block")
        p = tuple(c.as_immutable() for c in blocks)
        m = p[0].rows
        k = _matrix(self.boundary, integral=True)
        if k.shape != (0, 0):
            k, _ = _delay_chart(k, m)
            if not all(x.is_Integer for x in k.inv()*_stack(p, k.rows//m)):
                raise ValueError("boundary rejects a polynomial column")
        object.__setattr__(self, "polynomial", p)
        object.__setattr__(self, "boundary", _hnf(k).as_immutable())

    @classmethod
    def from_fraction(cls, numerators, denominator) -> "BlockBehavior":
        """Recover polynomial generators and a sufficient boundary."""
        a, b = _fraction(numerators, denominator)
        cutoff = len(residual_chain(a, b))-2
        p = _witness(a, b, cutoff)
        if not cutoff:
            return cls(p, eye(0))
        den = block_convolution((eye(a[0].rows)*c for c in b), cutoff)
        return cls(p, acceptance_lattice(den.inv()*block_convolution(a, cutoff)))

    @classmethod
    def from_equation(cls, equation: StateEquation) -> "BlockBehavior":
        return cls.from_fraction(*presentation(equation))

    @property
    def inputs(self):
        return self.polynomial[0].rows

    @property
    def cutoff(self):
        return self.boundary.rows//self.inputs

    @property
    def ratio(self):
        return abs(int(self.polynomial[0].det()))

    def lattice(self, n: int) -> ImmutableMatrix:
        """Column HNF at any horizon. Shorter tests prepend zero blocks."""
        if type(n) is not int or n < 0:
            raise ValueError("expected a nonnegative horizon")
        m, k = self.inputs, self.cutoff
        if n == k:
            return self.boundary
        if n < k:
            return acceptance_lattice(self.boundary.inv()[:, (k-n)*m:])
        columns = block_convolution(self.polynomial, n)[:, :(n-k)*m]
        boundary = zeros((n-k)*m, k*m).col_join(self.boundary)
        return _hnf(columns.row_join(boundary)).as_immutable()

    def index(self, n: int) -> int:
        if type(n) is not int or n < 0:
            raise ValueError("expected a nonnegative horizon")
        if n < self.cutoff:
            return int(self.lattice(n).det())
        return int(self.boundary.det()) * self.ratio**(n-self.cutoff)

    def accepts(self, word) -> bool:
        """Test integer input blocks by peeling, without running a bank."""
        m = self.inputs
        xs = []
        for v in word:
            block = _matrix([tuple(v)], integral=True).T
            if block.shape != (m, 1):
                raise ValueError("wrong input block size")
            xs.append(block)
        inv = self.polynomial[0].inv()
        for i in range(len(xs)-self.cutoff):
            c = inv*xs[i]
            if not all(z.is_Integer for z in c):
                return False
            for j, a in enumerate(self.polynomial[1:len(xs)-i], 1):
                xs[i+j] -= a*c
        if not self.cutoff:
            return True
        tail = [zeros(m, 1)]*max(0, self.cutoff-len(xs)) + xs[-self.cutoff:]
        return all(z.is_Integer for z in self.boundary.inv()*Matrix.vstack(*tail))

    def contained_in(self, other: "BlockBehavior") -> bool:
        """Do all words passing our tests pass the other tests, at all N?"""
        if self.inputs != other.inputs:
            raise ValueError("different input dimensions")
        k = max(self.cutoff, other.cutoff)
        return (all(z.is_Integer for z in other.lattice(k).inv()*self.lattice(k))
                and _integral_coordinates(other.polynomial, self.polynomial))

    def equivalent(self, other: "BlockBehavior") -> bool:
        # Equal index on the common boundary and equal growth suffice
        # for the reverse inclusion once forward inclusion is proved.
        return (self.contained_in(other) and self.ratio == other.ratio
                and self.index(max(self.cutoff, other.cutoff))
                == other.index(max(self.cutoff, other.cutoff)))

    @cached_property
    def channels(self):
        return block_width(self.lattice(self.cutoff+1), self.inputs)

    def synthesize(self) -> StateEquation | None:
        """Minimum width. None is the empty bank. State need not be minimal."""
        n, m = self.cutoff+1, self.inputs
        taps = terminal_bank(self.lattice(n), m)
        s = taps[0].rows
        if not s:
            return None
        # Complete just these taps by setting later coefficients of H P
        # to zero. The internal u=P^(-1)x never becomes an extra test.
        product = block_convolution(taps, n)*_stack(self.polynomial, n)
        if not all(z.is_Integer for z in product):
            raise ArithmeticError("nonintegral boundary character product")
        return from_right_fraction(
            tuple(product[i:i+s, :] for i in range(0, product.rows, s)), self.polynomial
        )


@dataclass(frozen=True)
class TerminalReach:
    """Reachable bases in coordinates scaled by scale, up to a fixed point."""
    scale: int
    chain: tuple[ImmutableMatrix, ...]

    @property
    def cutoff(self):
        return len(self.chain)-2

    def lattice(self, n: int) -> ImmutableMatrix:
        """Integral terminal states at horizon n (possibly lower rank)."""
        if type(n) is not int or n < 0:
            raise ValueError("expected a nonnegative horizon")
        b = self.chain[min(n, self.cutoff)]
        return _hnf((b/self.scale)*acceptance_lattice(b/self.scale)).as_immutable()


def terminal_reach(equation: StateEquation, *, external=False, internal=False,
                   input_basis=None) -> TerminalReach:
    """Uniform zero-start terminal-integral reachability.

    Optional tests constrain all outputs or every state. For a terminal
    integer state, Gauss's lemma bounds *all* intermediate denominators
    by the content of det(d(tI-A)), for d clearing A and the injection.
    Iterate inside that grid and intersect with the terminal integers last.
    """
    r, m = equation.registers, equation.B.cols
    basis = eye(m) if input_basis is None else _matrix(input_basis, integral=True)
    if basis.shape != (m, m) or not basis.det():
        raise ValueError("expected a full integral input basis")
    a, b = equation.A, equation.B*basis
    scale = 1
    if not internal and r:
        d = lcm(*(int(x.q) for x in [*a, *b]))
        t = Symbol("t")
        scale = int(Poly((d*(t*eye(r)-a)).det(), t, domain=ZZ).content())
    grid = zeros(r, 0)
    chain = [grid.as_immutable()]
    while True:
        transition = (a*grid).row_join(scale*b)
        test = transition
        if external:
            readings = (equation.C*grid/scale).row_join(equation.D*basis)
            test = test.col_join(readings)
        grid = _hnf(transition*acceptance_lattice(test))
        chain.append(grid.as_immutable())
        if chain[-1] == chain[-2]:
            return TerminalReach(scale, tuple(chain))


def main():
    a = (Matrix([[2, 2], [0, 0]]), Matrix([[0, 0], [1, -1]]))
    behavior = BlockBehavior.from_fraction(a, (4,))
    print("First projection", behavior.polynomial[0].tolist())
    print("Boundary", behavior.boundary.tolist())
    print("Indices", [behavior.index(i) for i in range(5)])
    print("Minimum outputs", behavior.channels)
    equation = behavior.synthesize()
    print("Reconstruction agrees", BlockBehavior.from_equation(equation).equivalent(behavior))


if __name__ == "__main__":
    main()
