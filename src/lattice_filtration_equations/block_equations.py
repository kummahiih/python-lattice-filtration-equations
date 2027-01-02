"""DSP V. Ordered rational state-space equations, compiled to DSP II gates.

Blocks are columns. A trace contains all states including the initial and
final ones. Only the exposed outputs constitute arithmetic observations.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property
from math import lcm

from sympy import ImmutableMatrix, Matrix, MatrixBase, Rational, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form

from ._rational import native_fraction
from .filter_equations import C, Circuit, Gate, boundary
from .block_characters import (
    _blocks, _fraction, _matrix as _validated, acceptance_lattice, block_convolution,
)


def _scalar(x):
    if type(x) not in (int, Fraction) and not isinstance(x, Rational):
        raise ValueError("expected an exact rational")
    return native_fraction(x)


def _matrix(rows):
    return _validated(rows).as_immutable()


def _column(values, size):
    if isinstance(values, MatrixBase) and values.shape != (size, 1):
        raise ValueError("expected a column")
    entries = [_scalar(x) for x in values]
    if len(entries) != size:
        raise ValueError("wrong number of coordinates")
    return ImmutableMatrix(size, 1, entries)


def _length(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative horizon")


@dataclass(frozen=True)
class Trace:
    states: tuple[ImmutableMatrix, ...]
    outputs: tuple[ImmutableMatrix, ...]


@dataclass(frozen=True)
class StateEquation:
    """s' = A s + B x, y = C s + D x. Positive input and output widths."""

    A: ImmutableMatrix
    B: ImmutableMatrix
    C: ImmutableMatrix
    D: ImmutableMatrix

    def __post_init__(self):
        for name in "ABCD":
            object.__setattr__(self, name, _matrix(getattr(self, name)))
        r, m, s = self.A.rows, self.B.cols, self.C.rows
        if not (m and s and self.A.cols == self.B.rows == self.C.cols == r
                and self.D.shape == (s, m)):
            raise ValueError("incompatible state, input or output dimensions")

    @property
    def registers(self):
        return self.A.rows

    def _compile(self, prefix="") -> Circuit:
        def names(letter, count):
            return tuple(f"{prefix}{letter}{i}" for i in range(count))

        inputs, outputs = names("x", self.B.cols), names("y", self.C.rows)
        states, updates = names("s", self.registers), names("u", self.registers)
        sources = states + inputs
        terms, gates, gains, sums = [], {}, {}, {}

        def emit(label, gate, parents):
            terms.append(C(*parents) * C(label))
            gates[label] = gate
            return label

        rows = self.A.row_join(self.B).col_join(self.C.row_join(self.D))
        for target, row in zip(updates + outputs, rows.tolist()):
            drivers = []
            for source, scale in zip(sources, row):
                if not scale:
                    continue
                if scale == 1:
                    drivers.append(source)
                else:
                    if (source, scale) not in gains:
                        gains[source, scale] = emit(f"{prefix}g{len(gains)}",
                                                    Gate("gain", Fraction(scale)), (source,))
                    drivers.append(gains[source, scale])
            # A zero row still needs one typed driver. Reuse an existing
            # sum by a fresh copy without collapsing distinct output ports.
            key = tuple(drivers)
            if not key:
                emit(target, Gate("gain", 0), (inputs[0],))
            elif len(key) == 1:
                emit(target, Gate("wire"), key)
            elif key in sums:
                emit(target, Gate("wire"), (sums[key],))
            else:
                sums[key] = emit(target, Gate("sum"), key)
        for state, update in zip(states, updates):
            emit(state, Gate("delay"), (update,))
        while len(terms) > 1:
            terms = [a+b for a, b in zip(terms[::2], terms[1::2])] + (
                [terms[-1]] if len(terms) % 2 else [])
        return Circuit(inputs, outputs, gates, boundary(terms[0], inputs, outputs))

    @cached_property
    def circuit(self) -> Circuit:
        """Treat the upstream term as immutable after compilation."""
        return self._compile()

    @property
    def term(self):
        return self.circuit.term

    @property
    def edges(self):
        return self.circuit.edges

    def run(self, inputs, initial=None) -> Trace:
        """Evaluate the actual connector graph, including every update wire."""
        r, net = self.registers, self.circuit
        z = ImmutableMatrix.zeros(r, 1) if initial is None else _column(initial, r)
        xs = tuple(_column(x, self.B.cols) for x in inputs)
        history = net.run({v: tuple(Fraction(x[j]) for x in xs)
                           for j, v in enumerate(net.inputs)},
                          {f"s{i}": Fraction(a) for i, a in enumerate(z)})

        def read(names):
            return tuple(ImmutableMatrix(len(names), 1, [history[v][k] for v in names])
                         for k in range(len(xs)))

        return Trace((z,) + read(tuple(f"u{i}" for i in range(r))), read(net.outputs))

    def serial_wiring(self, other: "StateEquation") -> Circuit:
        """Fresh internal names and *matched* ports. Keep all physical states."""
        if self.C.rows != other.B.cols:
            raise ValueError("serial interface mismatch")
        first, second = self._compile("L."), other._compile("R.")
        gates = {**first.gates, **second.gates}
        graph = first.term + second.term
        for source, sink in zip(first.outputs, second.inputs):
            graph += C(source) * C(sink)
            gates[sink] = Gate("wire")
        return Circuit(first.inputs, second.outputs, gates,
                       boundary(graph, first.inputs, second.outputs))

    def then(self, other: "StateEquation") -> "StateEquation":
        """Eliminate the matched interface algebraically. State order is L, R."""
        if self.C.rows != other.B.cols:
            raise ValueError("serial interface mismatch")
        return StateEquation(
            self.A.row_join(zeros(self.registers, other.registers)).col_join(
                (other.B*self.C).row_join(other.A)),
            self.B.col_join(other.B*self.D), (other.D*self.C).row_join(other.C),
            other.D*self.D)

    def observation(self, horizon: int) -> ImmutableMatrix:
        """Chronological zero-start block Toeplitz matrix."""
        _length(horizon)
        if not horizon:
            return ImmutableMatrix.zeros(0)
        taps = [self.D]
        v = self.B
        for _ in range(horizon-1):
            taps.append(self.C*v)
            v = self.A*v
        return block_convolution(taps, horizon)

    def _reach(self, n, injection):
        """Columns in increasing age of the injected block."""
        v, blocks = injection, []
        for _ in range(n):
            blocks.append(v)
            v = self.A*v
        return Matrix.hstack(*blocks) if blocks else zeros(self.registers, 0)

    def _hankel(self):
        n = self.registers
        if not n:
            return zeros(0), zeros(0)
        obs = Matrix.vstack(*(self.C*self.A**i for i in range(n)))
        reach = self._reach(n, self.B)
        return obs*reach, obs*self.A*reach

    def minimal(self) -> "StateEquation":
        """Ho–Kalman realization for the numerical transfer at zero start."""
        h, shifted = self._hankel()
        cols = h.rref()[1]
        if not cols:
            return StateEquation(zeros(0), zeros(0, self.B.cols), zeros(self.C.rows, 0), self.D)
        rows = h[:, cols].T.rref()[1]
        left = h[rows, cols].inv()
        return StateEquation(left*shifted[rows, cols], left*h[rows, :self.B.cols],
                             h[:self.C.rows, cols], self.D)

    def same_transfer(self, other: "StateEquation") -> bool:
        """Zero-state equality at every horizon via the difference realization."""
        if self.D != other.D:
            return False
        v, w = self.B, other.B
        for _ in range(self.registers + other.registers):
            if self.C*v != other.C*w:
                return False
            v, w = self.A*v, other.A*w
        return True

    def reachable_grid(self, horizon: int, *, terminal=False, internal=False,
                       external=False, input_basis=None) -> ImmutableMatrix:
        """Zero-start terminal generators for integer words.

        Optional conditions are cumulative. Internal requires every state
        integral including the terminal one. The basis acts per input block.
        """
        _length(horizon)
        m = self.B.cols
        basis = eye(m) if input_basis is None else _matrix(input_basis)
        if basis.shape != (m, m) or not all(a.is_Integer for a in basis) or not basis.det():
            raise ValueError("expected an integer full input basis")
        width = m*horizon
        state = zeros(self.registers, width)
        tests = []
        for j in range(horizon):
            if external:
                y = Matrix(self.C*state)
                y[:, j*m:(j+1)*m] += self.D*basis
                tests.extend(y.tolist())
            state = Matrix(self.A*state)
            state[:, j*m:(j+1)*m] += self.B*basis
            if internal:
                tests.extend(state.tolist())
        if terminal and not internal:
            tests.extend(state.tolist())
        if tests and width:
            state = state*acceptance_lattice(tests)
        scale = lcm(*(a.denominator for a in state))
        return (hermite_normal_form((scale*state).applyfunc(int))/scale).as_immutable()

    def reach_stabilizes(self, *, external_behavior=None) -> bool:
        """Stabilization of reachable groups with no state integrality tests.

        Supply BlockBehavior.from_equation(self) for integral public histories.
        More generally use any prescribed, compatible BlockBehavior on these
        input ports. No relation to the equation is assumed or checked.
        """
        injection = self.B
        if external_behavior is not None:
            behavior = external_behavior
            if behavior.inputs != self.B.cols:
                raise ValueError("input dimension mismatch")
            ell = max(behavior.cutoff + 1, len(behavior.polynomial))
            injection = zeros(*self.B.shape)
            for i in range(ell):
                injection = self.A*injection
                if i < len(behavior.polynomial):
                    injection += self.B*behavior.polynomial[i]
        reach = self._reach(self.registers, injection)
        cols = reach.rref()[1]
        if not cols:
            return True
        basis = reach[:, cols]
        rows = basis.T.rref()[1]
        restricted = basis[rows, :].inv()*(self.A*basis)[rows, :]
        return all(a.is_Integer for a in restricted.charpoly().all_coeffs())


def from_fraction(numerators, denominator) -> StateEquation:
    """A(t)/b(t), coefficient matrices and scalars both in increasing degree."""
    a, b = _fraction(numerators, denominator)
    return from_right_fraction(a, tuple(c*eye(a[0].cols) for c in b))


def from_right_fraction(numerators, denominator) -> StateEquation:
    """A(t) P(t)^(-1) for integer matrices and P(0) invertible over Q."""
    a = _blocks(numerators, integral=True)
    p = _blocks(denominator, integral=True)
    s, m = a[0].shape
    if not s or p[0].shape != (m, m) or not p[0].det():
        raise ValueError("need a nonempty output and nonsingular input denominator")
    order = max(len(a), len(p)) - 1
    r = m*order
    # Delays store previous blocks of u, where P(t) u = x.
    inv = p[0].inv()
    A, B, C = zeros(r), zeros(r, m), zeros(s, r)
    if order:
        B[:m, :] = inv
        A[m:, :-m] = eye(r-m)
        for i in range(1, order+1):
            segment = slice((i-1)*m, i*m)
            if i < len(p):
                A[:m, segment] = -inv*p[i]
            if i < len(a):
                C[:, segment] = a[i]
        C += a[0]*A[:m, :]
    return StateEquation(A, B, C, a[0]*inv)


def main():
    eq = from_fraction((Matrix([[1, -1], [1, -1]]),), (2, -1))
    reduced = eq.minimal()
    print("Physical and minimal numerical registers", eq.registers, reduced.registers)
    print("Transfer preserved", eq.same_transfer(reduced))
    print("Terminal state", eq.run([(3, 1), (2, -1)]).states[-1].T)
    print("Unconstrained reach stabilizes", eq.reach_stabilizes())


if __name__ == "__main__":
    main()
