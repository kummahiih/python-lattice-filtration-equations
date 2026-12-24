"""DSP V. Observable chart graphs, guarded saturation and additive replay.

Every domain and splitting map uses *common* rational coordinates. Execution
takes an initial state in the source implementation's physical coordinates.
Graphs are directed. A rewrite takes no ticks.
"""
from collections import deque
from dataclasses import dataclass
from itertools import combinations
from math import gcd, lcm

from sympy import ZZ, ImmutableMatrix, Matrix, diag, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp

from .block_equations import StateEquation, _column, _matrix
from .stream_swaps import _domain


def _integer(a):
    return all(x.is_Integer for x in a)


def _clear(a):
    return lcm(*(x.denominator for x in a))


def _basis(a):
    d = _clear(a)
    return (hermite_normal_form((d*a).applyfunc(int))/d).as_immutable()


def _inside(a, b):
    return _integer(b.inv()*a)


def _meet(a, b):
    return _basis(a*Matrix(_domain(a.rows, (b.inv()*a).tolist())))


def _sum(plans):
    return _basis(Matrix.hstack(*(p.domain for p in plans)))


def _section(plans, basis):
    """Split basis columns by integer coefficients, then extend linearly."""
    n = basis.rows
    h = basis.inv()*Matrix.hstack(*(p.domain for p in plans))
    d, u, v = smith_normal_decomp(h, domain=ZZ)
    if d[:, :n] != eye(n):
        raise ArithmeticError("expected a surjection onto the sum lattice")
    coefficients = v[:, :n]*u
    if not _integer(coefficients) or h*coefficients != eye(n):
        raise ArithmeticError("invalid integer right inverse")
    return tuple((p.domain*coefficients[i*n:(i+1)*n, :]*basis.inv()).as_immutable()
                 for i, p in enumerate(plans))


@dataclass(frozen=True)
class Program:
    """A derivation. A non-leaf records just its endpoints in vertices."""
    kind: str
    vertices: tuple[int, ...]
    domain: ImmutableMatrix
    children: tuple["Program", ...] = ()
    maps: tuple[ImmutableMatrix, ...] = ()

    @property
    def ends(self):
        return self.vertices[0], self.vertices[-1]


def _split(plans):
    if len(plans) == 1:
        return plans[0]
    basis = _sum(plans)
    return Program("split", plans[0].ends, basis, plans, _section(plans, basis))


class ChartGraph:
    """Implement one equation in several rational state coordinate systems."""

    def __init__(self, equation, charts, edges):
        self.base = equation
        n = equation.registers
        self.charts = tuple(map(_matrix, charts))
        if (not self.charts or not n or
                any(p.shape != (n, n) or not p.det() for p in self.charts)):
            raise ValueError("need invertible charts of positive state dimension")
        self.grids = tuple(_basis(p.inv()) for p in self.charts)
        self.edges = frozenset((self._vertex(a), self._vertex(b)) for a, b in edges)

    def _vertex(self, v):
        if type(v) is not int or not 0 <= v < len(self.charts):
            raise ValueError("invalid vertex")
        return v

    def equation(self, v):
        p, q = self.charts[self._vertex(v)], self.base
        return StateEquation(p*q.A*p.inv(), p*q.B, q.C*p.inv(), q.D)

    def endpoint(self, u, v):
        return _meet(self.grids[self._vertex(u)], self.grids[self._vertex(v)])

    def frontier(self, u, v):
        """Nondominated single walks, by lattice inclusion and edge count."""
        self._vertex(v)
        seed = Program("walk", (u,), self.grids[self._vertex(u)])
        labels = [[] for _ in self.charts]
        labels[u].append(seed)
        queue = deque([seed])
        edges = sorted(self.edges)
        while queue:
            p = queue.popleft()
            a = p.vertices[-1]
            if a == v or p not in labels[a]:
                continue
            for i, j in edges:
                if i != a:
                    continue
                b = _meet(p.domain, self.grids[j])
                walk = p.vertices+(j,)
                if any(len(q.vertices) <= len(walk) and _inside(b, q.domain)
                       for q in labels[j]):
                    continue
                labels[j] = [q for q in labels[j] if not
                             (len(q.vertices) >= len(walk) and _inside(q.domain, b))]
                new = Program("walk", walk, b)
                labels[j].append(new)
                queue.append(new)
        return tuple(labels[v])

    def index_pair(self, u, v):
        """Indices relative to E. Return (join index, gcd of path indices)."""
        plans = self.frontier(u, v)
        if not plans:
            raise ValueError("no directed path")
        det = abs(self.endpoint(u, v).det())
        return (int(abs(_sum(plans).det())/det),
                gcd(*(int(abs(p.domain.det())/det) for p in plans)))

    def minimum_cover(self, u, v):
        """Fewest single walks covering the endpoint by sum, then fewest edges."""
        paths, e = self.frontier(u, v), self.endpoint(u, v)
        if not paths or _sum(paths) != e:
            return None
        for k in range(1, len(paths)+1):
            best = min((ps for ps in combinations(paths, k) if _sum(ps) == e),
                       key=lambda ps: sum(len(p.vertices) for p in ps), default=None)
            if best:
                return _split(best)
        raise ArithmeticError("the complete frontier should cover the endpoint")

    def saturate(self):
        """Greatest attainable guard per pair for arbitrary nesting.

        The finite fixed point retains a witnessing derivation, without
        minimizing its size. Missing pairs have no derivation.
        """
        plans = {(i, i): Program("walk", (i,), g) for i, g in enumerate(self.grids)}
        for i, j in sorted(self.edges):
            if i != j:
                plans[i, j] = Program("walk", (i, j), self.endpoint(i, j))
        changed = True
        while changed:
            changed = False
            snapshot = tuple(plans.values())
            for left in snapshot:
                i, j = left.ends
                for right in snapshot:
                    k, end = right.ends
                    if j != k or i == end:
                        continue
                    grid = _meet(left.domain, right.domain)
                    old = plans.get((i, end))
                    if old is not None and _inside(grid, old.domain):
                        continue
                    new = Program("then", (i, end), grid, (left, right))
                    if old is not None and not _inside(old.domain, grid):
                        new = _split((old, new))
                    plans[i, end] = new
                    changed = True
        return plans

    def verify(self, p):
        """Replay a guard proof using inclusions. Accept sound restrictions."""
        if (not isinstance(p, Program) or not p.vertices or
                not all(isinstance(t, tuple) for t in (p.vertices, p.children, p.maps)) or
                any(type(v) is not int or not 0 <= v < len(self.charts) for v in p.vertices)):
            return False
        n, b = self.base.registers, p.domain
        if (not isinstance(b, ImmutableMatrix) or b.shape != (n, n) or
                not all(x.is_Rational for x in b) or not b.det()):
            return False
        if p.kind == "walk":
            return (not p.children and not p.maps and
                    all(edge in self.edges for edge in zip(p.vertices, p.vertices[1:])) and
                    all(_integer(self.charts[v]*b) for v in p.vertices))
        if len(p.vertices) != 2 or not p.children or not all(map(self.verify, p.children)):
            return False
        if p.kind == "then" and len(p.children) == 2:
            left, right = p.children
            return (not p.maps and (left.ends[0], right.ends[1]) == p.ends and
                    left.ends[1] == right.ends[0] and
                    all(_inside(b, q.domain) for q in p.children))
        return (p.kind == "split" and len(p.maps) == len(p.children) and
                all(q.ends == p.ends and isinstance(s, ImmutableMatrix) and
                    s.shape == (n, n) and all(x.is_Rational for x in s) and _inside(s*b, q.domain)
                    for q, s in zip(p.children, p.maps)) and sum(p.maps, zeros(n)) == eye(n))

    def verify_saturation(self, plans):
        """Check witnesses and maximality without rerunning saturation.

        Check inclusions of intersections by dual lattice sums, independently
        of the incremental primal domain calculation.
        """
        if any(not self.verify(p) or p.ends != key for key, p in plans.items()):
            return False
        dual = {key: p.domain.inv().T for key, p in plans.items()}

        def covers(i, j, a, b):
            return ((i, j) in dual and
                    _inside(dual[i, j], _basis(a.row_join(b))))

        for i, grid in enumerate(self.grids):
            if (i, i) not in plans or not _inside(grid, plans[i, i].domain):
                return False
        for i, j in self.edges:
            if not covers(i, j, self.charts[i].T, self.charts[j].T):
                return False
        return all(covers(i, end, a, b) for (i, j), a in dual.items()
                   for (k, end), b in dual.items() if j == k)

    def _initial(self, plan, initial):
        if not self.verify(plan):
            raise ValueError("invalid derivation")
        w = self.charts[plan.ends[0]].inv()*_column(initial, self.base.registers)
        if not _inside(w, plan.domain):
            raise ValueError("state outside the certified guard")
        return w

    def _replay(self, p, w):
        """Return the physical target state after all intermediate transports."""
        if p.kind == "walk":
            source = self.charts[p.vertices[0]]
            z = source*w
            for v in p.vertices[1:]:
                target = self.charts[v]
                z = target*source.inv()*z
                if not _integer(z):
                    raise ArithmeticError("nonintegral intermediate state")
                source = target
            return z
        if p.kind == "then":
            left, right = p.children
            z = self._replay(left, w)
            return self._replay(right, self.charts[left.ends[1]].inv()*z)
        return sum((self._replay(q, s*w) for q, s in zip(p.children, p.maps)),
                   ImmutableMatrix.zeros(w.rows, 1))

    def restart(self, plan, initial):
        """Replay even nested derivations. Recombine before the next tick."""
        return self._replay(plan, self._initial(plan, initial))

    def synchronized(self, plan):
        """Solve both commuting squares with integer input maps for a fixed split.

        Return a new witnessed split and its input maps, or None if impossible.
        Integrality during future execution requires separate invariance.
        """
        if not self.verify(plan) or plan.kind != "split":
            raise ValueError("expected a verified split")
        a, b = self.base.A, self.base.B
        n, m = b.shape
        count, inv = len(plan.children), plan.domain.inv()
        width = n*n+m*m

        def decode(z):
            def block(k, size):
                return ImmutableMatrix(size, size, z[k:k+size*size])
            states = tuple(q.domain*block(i*width, n)*inv
                           for i, q in enumerate(plan.children))
            inputs = tuple(block(i*width+n*n, m) for i in range(count))
            return states, inputs

        def column(z):
            states, inputs = decode(z)
            out = list(sum(states, zeros(n))) + list(sum(inputs, zeros(m)))
            for s, r in zip(states, inputs):
                out.extend(a*s-s*a)
                out.extend(s*b-b*r)
            return Matrix(out)

        basis = eye(width*count)
        h = Matrix.hstack(*(column(basis[:, j]) for j in range(basis.cols)))
        rhs = Matrix(list(eye(n))+list(eye(m))+[0]*(h.rows-width))
        scale = _clear(h)
        h, rhs = scale*h, scale*rhs
        d, u, v = smith_normal_decomp(h, domain=ZZ)
        if u*h*v != d or not d.is_diagonal() or abs(u.det()) != 1 or abs(v.det()) != 1:
            raise ArithmeticError("invalid Smith decomposition")
        y = u*rhs
        z = zeros(h.cols, 1)
        for i, value in enumerate(d.diagonal()):
            if value:
                z[i] = y[i]/value
        if d*z != y or not _integer(z):
            return None
        states, inputs = decode(v*z)
        return Program("split", plan.ends, plan.domain, plan.children, states), inputs

    def parallel(self, plan, initial, input_maps=None):
        """Compile a flat cover to a single equation with separate state banks.

        Return (equation, stacked initial state, state recombination matrix).
        Integrality is required during rewriting only.
        """
        w = self._initial(plan, initial)
        branches = plan.children if plan.kind == "split" else (plan,)
        if any(q.kind != "walk" for q in branches):
            raise ValueError("parallel execution requires a flat plan")
        n, m = self.base.registers, self.base.B.cols
        count = len(branches)
        if input_maps is None:
            input_maps = (eye(m),)+(zeros(m),)*(count-1)
        drives = tuple(map(_matrix, input_maps))
        if (len(drives) != count or any(h.shape != (m, m) for h in drives)
                or sum(drives, zeros(m)) != eye(m)):
            raise ValueError("input split must sum to the identity")
        target = self.equation(plan.ends[1])
        parts = plan.maps or (eye(n),)
        seed = Matrix.vstack(*(self._replay(q, s*w) for q, s in zip(branches, parts)))
        join = Matrix.hstack(*(eye(n) for _ in parts))
        copies = StateEquation(diag(*([target.A]*count)),
                               Matrix.vstack(*(target.B*h for h in drives)),
                               target.C*join, target.D)
        return copies, seed.as_immutable(), join.as_immutable()


def diamond():
    """Two incomparable parity guards. Endpoints differ by a state swap."""
    swap = Matrix([[0, 1], [1, 0]])
    base = StateEquation(swap, eye(2), eye(2), eye(2))
    return ChartGraph(base, (eye(2), diag(2, 1).inv(), diag(1, 2).inv(), swap),
                      ((0, 1), (0, 2), (1, 3), (2, 3)))


def main():
    g = diamond()
    print("Join index and path-index gcd", g.index_pair(0, 3))
    plan = g.minimum_cover(0, 3)
    print("Paths", [p.vertices for p in plan.children])
    eq, z, join = g.parallel(plan, (1, 1))
    trace = eq.run([(2, 3)], z)
    print("Parallel registers", eq.registers)
    print("Combined target state", (join*trace.states[-1]).T)


if __name__ == "__main__":
    main()
