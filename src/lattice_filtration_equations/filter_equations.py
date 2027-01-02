"""DSP II. A clocked rational interpretation of ordinary category terms.

The connector only records directed edges. The additional gate table and
ordered interfaces give those edges a signal meaning. All delay cells
read before the combinational step and commit simultaneously afterwards.
"""
from collections.abc import Mapping, Sequence
from contextvars import ContextVar
from dataclasses import dataclass, field
from fractions import Fraction
from graphlib import TopologicalSorter
from types import MappingProxyType

from category_equations import Category, EquationMap, from_operator, get_route

from ._rational import native_fraction
from .semantics import context_equal
from .weighted_kernels import MeasuredSet, WeightedKernel

Scalar = int | Fraction
Edge = tuple[str, str]
_capture: ContextVar[set[Edge] | None] = ContextVar("filter_edges", default=None)


def _connect(source: str, sink: str) -> None:
    edges = _capture.get()
    if edges is not None:
        edges.add((source, sink))


# One connector for comparisons across independently constructed terms.
I, O, C = from_operator(_connect)


def evaluated(term: Category) -> frozenset[Edge]:
    """Collect actual callback arguments with the shared DSP connector."""
    if (term.operator is not _connect or term.operations.operator is not _connect
            or any(op.operator is not _connect for op in term.operations)):
        raise ValueError("use the DSP connector throughout")
    edges: set[Edge] = set()
    token = _capture.set(edges)
    try:
        term.evaluate()
    finally:
        _capture.reset(token)
    return frozenset(edges)


def boundary(term: Category, inputs: Sequence[str], outputs: Sequence[str]) -> Category:
    """GraphAlgebra.repair with two edge-free boundary terms."""
    old = C(*term.sinks)*O + O*C(*term.sources)
    return term - old + (C(*inputs)*O + O*C(*outputs))


def exact(value: Scalar) -> Fraction:
    if type(value) not in (int, Fraction):
        raise ValueError("expected an integer or Fraction")
    return native_fraction(value)


@dataclass(frozen=True)
class Gate:
    kind: str
    factor: Scalar = 1

    def __post_init__(self):
        if self.kind not in ("gain", "sum", "wire", "delay"):
            raise ValueError("unknown gate")
        object.__setattr__(self, "factor", exact(self.factor))
        if self.kind != "gain" and self.factor != 1:
            raise ValueError("only a gain carries a coefficient")


@dataclass(frozen=True)
class Circuit:
    """Compile a snapshot of a term. Treat upstream terms as immutable.

    Inputs have no predecessors. A sum reads two or more distinct labels.
    All other gates are unary. Output names can also feed internal ports.
    """
    inputs: tuple[str, ...]
    outputs: tuple[str, ...]
    gates: Mapping[str, Gate]
    term: Category
    edges: frozenset[Edge] = field(init=False)
    _parents: Mapping[str, tuple[str, ...]] = field(init=False, repr=False)
    _order: tuple[str, ...] = field(init=False, repr=False)

    def __post_init__(self):
        for names, actual in ((self.inputs, self.term.sinks),
                              (self.outputs, self.term.sources)):
            if (type(names) is not tuple or not names or len(set(names)) != len(names)
                    or set(names) != actual):
                raise ValueError("ordered ports must match the exposed interface")
        nodes = set(self.inputs) | set(self.gates)
        if (any(type(v) is not str or not v for v in nodes)
                or set(self.inputs).intersection(self.gates)
                or not set(self.outputs) <= nodes
                or any(type(g) is not Gate for g in self.gates.values())):
            raise ValueError("expected named inputs and typed gates")
        edges = evaluated(self.term)
        parents = {v: [] for v in self.gates}
        for u, v in edges:
            if u not in nodes or v not in parents:
                raise ValueError("unknown vertex or driven input")
            parents[v].append(u)
        schedule = TopologicalSorter()
        for v, gate in self.gates.items():
            n = len(parents[v])
            if (n < 2 if gate.kind == "sum" else n != 1):
                raise ValueError(f"wrong number of predecessors at {v}")
            schedule.add(v, *(() if gate.kind == "delay" else parents[v]))
        object.__setattr__(self, "edges", edges)
        object.__setattr__(self, "gates", MappingProxyType(dict(self.gates)))
        object.__setattr__(self, "_parents", MappingProxyType(
            {v: tuple(sorted(us)) for v, us in parents.items()}))
        # CycleError (a ValueError) rejects instantaneous loops, even soluble ones.
        object.__setattr__(self, "_order", tuple(v for v in schedule.static_order()
                         if v in self.gates and self.gates[v].kind != "delay"))

    def run(self, records: Mapping[str, Sequence[Scalar]],
            initial: Mapping[str, Scalar] | None = None) -> dict[str, tuple[Fraction, ...]]:
        """Return every vertex history, including the pre-update delay readings."""
        if set(records) != set(self.inputs):
            raise ValueError("one record per input required")
        records = {v: tuple(map(exact, xs)) for v, xs in records.items()}
        n = len(records[self.inputs[0]])
        if any(len(xs) != n for xs in records.values()):
            raise ValueError("input lengths differ")
        initial = {} if initial is None else initial
        state = {v: exact(initial.get(v, 0)) for v, g in self.gates.items()
                 if g.kind == "delay"}
        if not set(initial) <= state.keys():
            raise ValueError("only delay cells have initial values")
        history = {v: [] for v in (*self.inputs, *self.gates)}
        for i in range(n):
            values = {v: xs[i] for v, xs in records.items()}
            values.update(state)
            for v in self._order:
                values[v] = self.gates[v].factor * sum(values[u] for u in self._parents[v])
            for v, value in values.items():
                history[v].append(value)
            state = {v: values[self._parents[v][0]] for v in state}
        return {v: tuple(xs) for v, xs in history.items()}

    def observe(self, n: int, names: tuple[str, ...] | None = None, *,
                final: bool = False) -> WeightedKernel:
        """Zero-state unit-mass matrix, in time-major order, by impulse tests."""
        names = self.outputs if names is None else names
        if type(n) is not int or n < 1:
            raise ValueError("positive record length required")
        if (not names or len(set(names)) != len(names)
                or not set(names) <= set(self.inputs) | set(self.gates)):
            raise ValueError("expected distinct observation vertices")
        def space(label, ports, ticks):
            labels = tuple(f"{i}:{v}" for i in ticks for v in ports)
            return MeasuredSet(label, labels, (1,)*len(labels))

        times = range(n-1, n) if final else range(n)
        columns = []
        for j in range(n):
            for port in self.inputs:
                run = self.run({v: tuple(int(i == j and port == v) for i in range(n))
                                for v in self.inputs})
                columns.append(tuple(run[v][i] for i in times for v in names))
        return WeightedKernel(space("input", self.inputs, range(n)),
                              space("reading", names, times), tuple(zip(*columns)))


def factor_join(budget: int = 100) -> tuple[Category, ...]:
    """Discover the shared destination. Never accept a near miss."""
    left = C("loop")*C("y") + C("drive")*C("y")
    right = C("loop", "drive")*C("y")
    search = EquationMap(I, O, C)
    result, path = get_route(left, right, budget, search)
    if search.get_cached(result) != search.get_cached(right):
        raise ValueError("route did not reach the requested tree")
    if not all(context_equal(t, left) for t in path):
        raise ArithmeticError("route changed context")
    return tuple(path)


def _section(a, b, x, y, prefix):
    d, f, g = (prefix + v for v in ("delay", "loop", "drive"))
    term = C(x)*C(g) + C(y)*C(d)*C(f) + C(f, g)*C(y)
    gates = {d: Gate("delay"), f: Gate("gain", a),
             g: Gate("gain", b), y: Gate("sum")}
    return gates, boundary(term, (x,), (y,))


def feedback(a: Scalar, b: Scalar = 1) -> Circuit:
    """y = a D y + b x. The accumulator is feedback(1)."""
    gates, term = _section(a, b, "x", "y", "")
    return Circuit(("x",), ("y",), gates, term)


def unfolded(a: Scalar, b: Scalar, n: int) -> Circuit:
    """A tapped delay line computing the first n terms of b/(1-aD)."""
    a, b = exact(a), exact(b)
    if type(n) is not int or n < 1:
        raise ValueError("positive number of taps required")
    return fir_bank((tuple(b*a**i for i in range(n)),))


def fir_bank(rows: Sequence[Sequence[Scalar]]) -> Circuit:
    """One input, a shared delay line and a nonempty bank of FIR filters.

    Each row lists taps in increasing delay order, including any zero taps.
    """
    rows = tuple(tuple(map(exact, row)) for row in rows)
    if not rows or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("a nonempty rectangular tap table is required")
    outputs = ("y",) if len(rows) == 1 else tuple(f"y{i}" for i in range(len(rows)))
    gates = {y: Gate("wire" if len(rows[0]) == 1 else "sum") for y in outputs}
    prev = "x"
    term = C(prev)
    for i, column in enumerate(zip(*rows)):
        if i:
            delay = f"d{i}"
            term += C(prev)*C(delay)
            gates[delay] = Gate("delay")
            prev = delay
        for y, gain in zip(outputs, column):
            tap = f"{y}.t{i}"
            term += C(prev)*C(tap)*C(y)
            gates[tap] = Gate("gain", gain)
    return Circuit(("x",), outputs, gates, boundary(term, ("x",), outputs))


def cascade(a: Scalar, b: Scalar, tags=("A", "B")) -> Circuit:
    """Unity-DC sections. Carry tags with physical blocks or fix them to slots."""
    a, b = exact(a), exact(b)
    if (len(tags) != 2 or tags[0] == tags[1]
            or any(type(t) is not str or not t for t in tags)):
        raise ValueError("expected two distinct section names")
    return _series((a, b), tags, ("u", "v"))


def _series(poles, tags, states):
    gates = {}
    for i, (a, tag, y) in enumerate(zip(poles, tags, states)):
        x = "x" if i == 0 else f"link{i}"
        section, factor = _section(a, 1-a, x, y, tag+".")
        gates.update(section)
        if i:
            gates[x] = Gate("wire")
            term = term * factor
        else:
            term = factor
    return Circuit(("x",), (states[-1],), gates, term)


def sections(poles: Sequence[Scalar]) -> Circuit:
    """Cascade in the given order, with updated states s0, s1, ... ."""
    values = tuple(map(exact, poles))
    if not values:
        raise ValueError("at least one pole is required")
    names = tuple(f"s{i}" for i in range(len(values)))
    return _series(values, names, names)


def swap_scale(a: Scalar, b: Scalar) -> Fraction:
    """Unique coefficient of u-v in the output-preserving state map."""
    a, b = exact(a), exact(b)
    if not b or a == 1:
        raise ValueError("the uniqueness theorem requires b != 0 and a != 1")
    return a*(1-b)/(b*(1-a))


def swap(t: Scalar, u: Scalar, v: Scalar) -> tuple[Fraction, Fraction]:
    t, u, v = exact(t), exact(u), exact(v)
    return v+t*(u-v), v


def held_pair(a: Scalar, m: int) -> Circuit:
    """Exact joint ZOH of two analog RCs with rates r, m*r and a=exp(-r*h)."""
    a = exact(a)
    if not 0 < a < 1 or type(m) is not int or m < 2:
        raise ValueError("expected 0 < a < 1 and integer rate ratio >= 2")
    b = a**m
    c = m*(a-b)/(m-1)
    first, term = _section(a, 1-a, "x", "u", "A.")
    term += (C("v")*C("B.delay")*C("B.loop") + C("A.delay")*C("cross")
             + C("x")*C("B.drive"))*C("v")
    gates = {**first, "B.delay": Gate("delay"), "B.loop": Gate("gain", b),
             "cross": Gate("gain", c), "B.drive": Gate("gain", 1-b-c), "v": Gate("sum")}
    return Circuit(("x",), ("v",), gates, boundary(term, ("x",), ("v",)))


def main() -> None:
    a, b = Fraction(1, 2), Fraction(1, 3)
    print("Join proof:", *factor_join(), sep="\n")
    for section in (feedback(a, 1-a), unfolded(a, 1-a, 3)):
        print(sorted(section.edges), section.run({"x": (2, 0, 0)})["y"])
    for system in (cascade(a, b), cascade(b, a, ("B", "A"))):
        print(system.observe(1, ("u", "v")).apply((3,)))
        print("Integral state index:", system.observe(2, ("u", "v")).integral_source().index)
    print("Joint hold vs extra hold:",
          held_pair(a, 2).observe(1).apply((1,)), cascade(a, a*a).observe(1).apply((1,)))


if __name__ == "__main__":
    main()
