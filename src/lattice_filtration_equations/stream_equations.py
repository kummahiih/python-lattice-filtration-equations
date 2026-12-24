"""DSP III. One finite wiring for a column of rational power series.

A_i and B are integer polynomials in the unit delay, constant first.
The graph is a python-category-equations term. DSP II's Circuit supplies
the ordered ports, gate semantics and simultaneous register updates.
"""
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property, reduce
from math import comb, lcm

from sympy import Matrix, Poly, Symbol, ZZ

from .filter_equations import C, Circuit, Gate, Scalar, boundary, exact
from .weighted_kernels import WeightedKernel


def _coefficients(values: Sequence[int]) -> tuple[int, ...]:
    row = tuple(values)
    if not row or any(type(x) is not int for x in row):
        raise ValueError("expected a nonempty integer coefficient list")
    end = len(row)
    while end > 1 and not row[end-1]:
        end -= 1
    return row[:end]


@dataclass(frozen=True)
class StreamBank:
    """One input, ordered outputs A_i/B and a shared delay line.

    Equality compares the supplied presentation after trimming trailing
    zeros. Use same_transfer for numerical equality across presentations.
    """
    numerators: tuple[tuple[int, ...], ...]
    denominator: tuple[int, ...]

    def __post_init__(self):
        rows = tuple(map(_coefficients, self.numerators))
        b = _coefficients(self.denominator)
        if not rows or not b[0]:
            raise ValueError("need at least one output and a nonzero constant denominator")
        object.__setattr__(self, "numerators", rows)
        object.__setattr__(self, "denominator", b)

    @property
    def registers(self) -> int:
        """Direct form II cost, minimal for the reduced numerical column."""
        return max(map(len, (self.denominator, *self.numerators))) - 1

    def reduced(self) -> "StreamBank":
        """Cancel the joint gcd in Z[t], including content, and fix B(0)>0."""
        t = Symbol("t")
        polys = [Poly.from_list(list(reversed(row)), t, domain=ZZ)
                 for row in (self.denominator, *self.numerators)]
        divisor = reduce(Poly.gcd, polys)
        if divisor.nth(0)*self.denominator[0] < 0:
            divisor = -divisor
        b, *rows = [tuple(map(int, reversed(p.exquo(divisor).all_coeffs())))
                    for p in polys]
        return StreamBank(tuple(rows), b)

    def same_transfer(self, other: "StreamBank") -> bool:
        """All ticks and all inputs, preserving channel order at zero start."""
        return self.reduced() == other.reduced()

    @classmethod
    def from_impulse(cls, records: Sequence[Sequence[Scalar]], bound: int) -> "StreamBank":
        """Recover the unique numerical transfer within a register budget.

        Supply at least 2*bound+1 impulse samples per channel, constant first.
        This certifies a fit within the chosen class. Longer observations
        from an unknown system without that bound can still disagree.
        """
        h = tuple(tuple(map(exact, row)) for row in records)
        if type(bound) is not int or bound < 0:
            raise ValueError("expected a nonnegative register bound")
        if (not h or len(h[0]) < 2*bound+1 or
                any(len(row) != len(h[0]) for row in h)):
            raise ValueError("need a rectangular impulse table of length >= 2*bound+1")
        # Set q_0=1. The tail of each product q*h must vanish past degree bound.
        system = [[row[k-j] for j in range(1, bound+1)] + [-row[k]]
                  for row in h for k in range(bound+1, len(row))]
        q = [Fraction(1)] + [Fraction(0)]*bound
        if system:
            echelon, pivots = Matrix(system).rref()
            if bound in pivots:
                raise ValueError("no transfer within the register bound")
            for i, j in enumerate(pivots):  # free variables set to zero
                q[j+1] = Fraction(echelon[i, bound])
        p = [[sum(q[j]*row[k-j] for j in range(k+1)) for k in range(bound+1)]
             for row in h]
        scale = lcm(*(x.denominator for row in (q, *p) for x in row))
        b, *rows = [tuple(int(scale*x) for x in row) for row in (q, *p)]
        return cls(tuple(rows), b).reduced()

    @cached_property
    def circuit(self) -> Circuit:
        """Compile B(D) u = x and y_j = A_j(D) u. Treat the term as immutable."""
        b = self.denominator
        gates = {"drive": Gate("gain", Fraction(1, b[0]))}
        term = C("x") * C("drive")
        line = ["u"] + [f"d{i}" for i in range(1, self.registers+1)]
        feeds = ["drive"]
        for i in range(1, len(line)):
            gates[line[i]] = Gate("delay")
            term += C(line[i-1]) * C(line[i])
            if i < len(b) and b[i]:
                name = f"loop{i}"
                gates[name] = Gate("gain", Fraction(-b[i], b[0]))
                term += C(line[i]) * C(name)
                feeds.append(name)
        gates["u"] = Gate("sum" if len(feeds) > 1 else "wire")
        term += C(*feeds) * C("u")

        outputs = tuple(f"y{j}" for j in range(len(self.numerators)))
        for y, row in zip(outputs, self.numerators):
            taps = []
            for i, a in enumerate(row):
                if a or len(row) == 1:  # Give even the zero output a driver.
                    name = f"{y}.t{i}"
                    gates[name] = Gate("gain", a)
                    term += C(line[i]) * C(name)
                    taps.append(name)
            gates[y] = Gate("sum" if len(taps) > 1 else "wire")
            term += C(*taps) * C(y)
        return Circuit(("x",), outputs, gates, boundary(term, ("x",), outputs))

    def one_gain(self) -> Circuit:
        """Realize the same numerical transfer with one signed gain and r delays.

        Copy, addition and wire gates are free in this cost model. Integer
        multiples use binary addition chains. The number of such gates can
        grow with the bit sizes of the transformed coefficients.
        """
        r = self.registers
        sign = 1 if self.denominator[0] > 0 else -1

        def transform(row, q):
            # (1+q u)^r P(u/(1+q u)), with a common choice of sign.
            return tuple(sum(sign*p*comb(r-i, j-i)*q**(j-i)
                             for i, p in enumerate(row[:j+1])) for j in range(r+1))

        # Coefficient j in the transformed denominator has a strictly
        # positive leading term |B(0)| binom(r,j) q^j.
        q = 1
        b = transform(self.denominator, q)
        while min(b) <= 0:
            q *= 2
            b = transform(self.denominator, q)

        gates = {}
        terms = []

        def emit(name, gate, parents):
            gates[name] = gate
            terms.append(C(*parents) * C(name))
            return name

        def join(name, parents):
            return emit(name, Gate("wire" if len(parents) == 1 else "sum"), parents)

        def multiple(source, n):
            # n is positive. Two occurrences of the same upstream edge
            # collapse, so give each doubling a fresh wire predecessor.
            value = source
            for bit in bin(n)[3:]:
                copy = emit(f"copy{len(gates)}", Gate("wire"), (value,))
                value = join(f"add{len(gates)}", (value, copy))
                if bit == "1":
                    value = join(f"add{len(gates)}", (value, source))
            return value

        # u = D/(1-qD), w_i = u^i z and sum b_i w_i = -x.
        line = [f"w{i}" for i in range(r+1)]
        for i in range(1, r+1):
            update = join(f"next{i}", (line[i-1], multiple(line[i], q)))
            emit(line[i], Gate("delay"), (update,))
        drive = join("drive", ["x"] + [multiple(line[i], b[i]) for i in range(1, r+1)])
        emit(line[0], Gate("gain", Fraction(-1, b[0])), (drive,))

        # Add c times the zero signal x + sum b_i w_i to -sum a_i w_i.
        # This gives nonnegative coefficients even for mixed signs or zero.
        outputs = tuple(f"y{j}" for j in range(len(self.numerators)))
        for y, row in zip(outputs, self.numerators):
            a = transform(row, q)
            c = max(1, *(-(-x//d) for x, d in zip(a, b)))
            parents = [multiple("x", c)]
            for w, x, d in zip(line, a, b):
                if c*d > x:
                    parents.append(multiple(w, c*d-x))
            join(y, parents)

        # Balance the tree to avoid a deep expression for long addition chains.
        while len(terms) > 1:
            terms = [a+b for a, b in zip(terms[::2], terms[1::2])] + (
                [terms[-1]] if len(terms) % 2 else [])
        return Circuit(("x",), outputs, gates, boundary(terms[0], ("x",), outputs))

    def run(self, xs: Sequence[Scalar]) -> tuple[tuple[Fraction, ...], ...]:
        """Zero-state output records in channel order."""
        trace = self.circuit.run({"x": xs})
        return tuple(trace[y] for y in self.circuit.outputs)

    def impulse(self, n: int) -> tuple[tuple[Fraction, ...], ...]:
        if type(n) is not int or n < 1:
            raise ValueError("positive impulse length required")
        return self.run((1,) + (0,)*(n-1))

    def observe(self, n: int) -> WeightedKernel:
        """The finite typed map, rows in time-major order."""
        return self.circuit.observe(n)

    def certifies(self, candidate: Circuit) -> bool:
        """Check any DSP II circuit against this specification for all horizons.

        Compare ports by position, ignoring names. With r delays a candidate
        has transfer P/Q of degrees at most r, Q(0)=1. Thus B P - A Q has
        degree at most r + registers. Test the impulse residual through this
        degree, including the last coefficient. No state transport is implied.
        """
        if (type(candidate) is not Circuit or len(candidate.inputs) != 1
                or len(candidate.outputs) != len(self.numerators)):
            return False
        r = sum(g.kind == "delay" for g in candidate.gates.values())
        impulse = (1,) + (0,)*(r+self.registers)
        trace = candidate.run({candidate.inputs[0]: impulse})
        for name, a in zip(candidate.outputs, self.numerators):
            h = trace[name]
            for i in range(len(impulse)):
                value = sum(b*h[i-j] for j, b in enumerate(self.denominator[:i+1]))
                if value != (a[i] if i < len(a) else 0):
                    return False
        return True


def main() -> None:
    from .filter_equations import cascade

    half = Fraction(1, 2)
    bank = StreamBank(((1,),), (4, -4, 1))
    print("Repeated pole", bank.impulse(4), bank.certifies(cascade(half, half)))
    pair = StreamBank(((1,), (0, 1)), (2, -1))
    print("Shared registers", pair.registers, "outputs", pair.run((2, -1, 0)))


if __name__ == "__main__":
    main()
