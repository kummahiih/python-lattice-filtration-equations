"""CLXXV. Compose and realize exact two-terminal integral boundary laws."""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_rational
from math import lcm

from category_equations import from_operator

from .port_lattices import PortLattice, port_lattice


@dataclass(frozen=True)
class TwoPort:
    """Current = conductance * drop, for drops in period times Z."""
    conductance: F
    period: int

    def __post_init__(self):
        object.__setattr__(self, "conductance", native_rational(self.conductance))
        if (type(self.conductance) not in (int, F) or self.conductance <= 0
                or type(self.period) is not int or self.period < 1
                or self.period % self.conductance.denominator):
            raise ValueError("Expected positive exact conductance and compatible period")
        object.__setattr__(self, "conductance", F(self.conductance))

    @classmethod
    def from_network(cls, net):
        if type(net) is not PortLattice or len(net.ports) != 2:
            raise ValueError("Expected a two-port network")
        return cls(net.response[0][0], net.index)

    @property
    def current_step(self):
        return int(self.period * self.conductance)

    @property
    def minimum_determinant(self):
        return self.period**2 // self.conductance.denominator

    def parallel(self, other):
        return TwoPort(self.conductance + other.conductance, lcm(self.period, other.period))

    def series(self, other):
        resistance = 1/self.conductance + 1/other.conductance
        step = lcm(self.current_step, other.current_step)
        return TwoPort(1/resistance, int(step*resistance))


def realize(law):
    """Return n, ports, edges attaining the minimum interior determinant.

    Invert the unit-edge series and parallel steps by Euclidean subtraction.
    Group consecutive parallel steps in a single weighted edge.
    """
    if type(law) is not TwoPort:
        raise ValueError("Expected a TwoPort law")
    p, q = law.conductance.as_integer_ratio()
    d = law.period // q
    n = 2 if d == 1 else d+2
    steps = []
    while p != q:
        if p > q:
            count = (p-1)//q
            steps.append(("parallel", count))
            p -= count*q
        else:
            count = (q-1)//p
            steps.append(("series", count))
            n += count
            q -= count*p
        if n > 32:
            raise ValueError("Construction exceeds the 32 vertex calculation limit")
    if n > 32:
        raise ValueError("Construction exceeds the 32 vertex calculation limit")
    # Start with a length-d unit path and, for d > 1, a second branch.
    edges = [(i, i+1, 1) for i in range(d)]
    end = d
    if d > 1:
        edges.extend([(0, d+1, 1), (d+1, d, d-1)])
    next_vertex = 2 if d == 1 else d+2
    for kind, count in reversed(steps):
        if kind == "parallel":
            edges.append((0, end, count))
        else:
            for _ in range(count):
                edges.append((end, next_vertex, 1))
                end = next_vertex
                next_vertex += 1
    return n, (0, end), tuple(edges)


def same_ports():
    """Unweighted graph expressions for a direct wire and a two-step path."""
    _, _, C = from_operator(lambda x, y: (x, y))
    left, right = C("left"), C("right")
    return left * right, left * C("middle") * right


def main():
    for d in (1, 2, 3, 5):
        law = TwoPort(F(3, 5), 5*d)
        graph = port_lattice(*realize(law))
        if TwoPort.from_network(graph) != law or graph.determinant != law.minimum_determinant:
            raise ArithmeticError("Realization mismatch")
        print(law.conductance, "period", law.period, "minimum determinant", graph.determinant)


if __name__ == "__main__":
    main()
