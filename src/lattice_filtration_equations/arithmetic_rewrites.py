"""DSP IV: conditional rewrites of normalized scalar-section equations.

Orders are permutations of *labels*, not of pole values. Matrices and
generator lists act on columns. The guard concerns state at rewrite time;
it does not assert closure under subsequent execution.
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from sympy import Matrix, eye, factorint, isprime
from sympy.matrices.normalforms import hermite_normal_form

from .filter_equations import exact, sections
from .stream_swaps import _domain, _poles, common_domain


def _integer_matrix(rows, n):
    b = Matrix(rows)
    if b.rows != n or any(not x.is_Integer for x in b):
        raise ValueError("expected an integer column-generator matrix")
    return b


def _rows(m):
    return tuple(tuple(Fraction(x) for x in row) for row in m.tolist())


def _inside(a, b):
    """Does the full column lattice a lie in the full column lattice b?"""
    return all(x.is_Integer for x in b.inv()*a)


def _adjacent(order):
    for i in range(len(order)-1):
        yield order[:i] + order[i:i+2][::-1] + order[i+2:]


def _prime(prime):
    if prime is not None and (type(prime) is not int or not isprime(prime)):
        raise ValueError("expected a prime or None")


def _bad(x, prime):
    return x.denominator != 1 if prime is None else x.denominator % prime == 0


def _valuation(x, p):
    def val(n):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return k
    return val(abs(x.numerator))-val(x.denominator)


@dataclass(frozen=True)
class Rejection:
    order: tuple[int, ...]
    row: int
    generator: int
    value: Fraction


@dataclass(frozen=True)
class RouteCertificate:
    """A complete component, exact BFS distances, and its rejected boundary.

    The path is empty on failure, otherwise includes both endpoints.
    A certificate is meaningful only with its original problem/grid/prime.
    """
    path: tuple[tuple[int, ...], ...]
    distances: tuple[tuple[tuple[int, ...], int], ...]
    boundary: tuple[Rejection, ...]


@dataclass(frozen=True)
class DomainRoute:
    path: tuple[tuple[int, ...], ...]
    basis: tuple[tuple[int, ...], ...]

    @property
    def index(self):
        return int(abs(Matrix(self.basis).det()))


@dataclass(frozen=True)
class PartialTransport:
    """An invertible rational map restricted to a full integer source grid.

    The range is an integer grid too. Matrices alone do not identify
    source and target *typed equations*; the caller must match the objects.
    """
    matrix: tuple
    domain: tuple

    def __post_init__(self):
        m = Matrix(self.matrix)
        if m.rows == 0 or m.rows != m.cols or not all(x.is_Rational for x in m) or not m.det():
            raise ValueError("expected an invertible rational matrix")
        b = _integer_matrix(self.domain, m.rows)
        if b.cols != m.rows or not b.det() or not all(x.is_Integer for x in m*b):
            raise ValueError("expected full integer domain and range")
        object.__setattr__(self,"matrix",_rows(m))
        object.__setattr__(self,"domain",_rows(hermite_normal_form(b)))

    @property
    def range(self):
        return hermite_normal_form((Matrix(self.matrix)*Matrix(self.domain)).applyfunc(int))

    def inverse(self):
        return PartialTransport(_rows(Matrix(self.matrix).inv()), _rows(self.range))

    def then(self, other):
        m, n = Matrix(self.matrix), Matrix(other.matrix)
        b, h = Matrix(self.domain), Matrix(other.domain)
        if m.rows != n.rows:
            raise ValueError("state dimensions must match")
        # x = b z; require h^{-1} m b z integral.
        k = Matrix(_domain(m.rows, _rows(h.inv()*m*b)))
        return PartialTransport(_rows(n*m), _rows(b*k))


class ArithmeticRewrites:
    """A finite, labelled family of actual clocked category equations."""

    def __init__(self, poles):
        self.poles = _poles(poles)
        self.odds = tuple(a/(1-a) for a in self.poles)
        self.n = len(self.poles)
        self.start = tuple(range(self.n))
        self._suffix = {frozenset(): (Fraction(1),)+(Fraction(0),)*(self.n-1)}
        self._inverse = self.chart(self.start).inv()

    def order(self, order):
        s = tuple(order)
        if any(type(i) is not int for i in s) or sorted(s) != list(self.start):
            raise ValueError("expected a permutation of labels")
        return s

    def suffix(self, labels):
        """One low-degree-first polynomial row (proper subsets only)."""
        s = frozenset(labels)
        if not s <= set(self.start) or len(s) == self.n:
            raise ValueError("expected a proper subset of labels")
        if s not in self._suffix:
            i = min(s)
            c = self.suffix(s-{i})
            self._suffix[s] = (c[0],)+tuple(x+self.odds[i]*y for x,y in zip(c[1:], c))
        return self._suffix[s]

    def chart(self, order):
        s = self.order(order)
        return Matrix([self.suffix(s[i+1:]) for i in self.start])

    def transport(self, target, source=None):
        inv = self._inverse if source is None else self.chart(source).inv()
        return self.chart(target)*inv

    def equation(self, order):
        """Use the existing normalized sections, shared connector and gate table."""
        return sections(tuple(self.poles[i] for i in self.order(order)))

    def grid_from_chart(self, *states):
        """Full grid generated by the all-path domain and supplied chart states.

        Each supplied common-chart column must map to an integer source state.
        Adding the all-path domain changes no admissibility question.
        """
        b = Matrix(common_domain(self.poles))
        for state in states:
            x = self.chart(self.start)*Matrix(tuple(map(exact, state)))
            b = b.row_join(_integer_matrix(x, self.n))
        return hermite_normal_form(b)

    def rejection(self, order, grid, prime=None):
        """Return the first rejected source generator/coordinate, or None."""
        _prime(prime)
        s, b = self.order(order), _integer_matrix(grid, self.n)
        return self._rejection(s, self._inverse*b, prime)

    def _rejection(self, order, chart_grid, prime):
        image = self.chart(order)*chart_grid
        for i in self.start:
            for j in range(image.cols):
                x = Fraction(image[i,j])
                if _bad(x, prime):
                    return Rejection(order, i, j, x)
        return None

    def route(self, target, grid, *, prime=None):
        """Complete induced-component BFS, with a replayable shortest/cut proof."""
        _prime(prime)
        t = self.order(target)
        w = self._inverse*_integer_matrix(grid, self.n)
        dist, parents, boundary = {self.start: 0}, {}, {}
        todo = deque([self.start])
        while todo:
            u = todo.popleft()
            for v in _adjacent(u):
                if v in dist or v in boundary:
                    continue
                reject = self._rejection(v, w, prime)
                if reject is not None:
                    boundary[v] = reject
                else:
                    dist[v] = dist[u]+1
                    parents[v] = u
                    todo.append(v)
        path = []
        if t in dist:
            v = t
            while v != self.start:
                path.append(v)
                v = parents[v]
            path.append(self.start)
        return RouteCertificate(tuple(reversed(path)), tuple(sorted(dist.items())),
                                tuple(boundary[v] for v in sorted(boundary)))

    def verify(self, target, grid, certificate, *, prime=None):
        """Check closure, witnesses and distance potential without rerunning BFS."""
        _prime(prime)
        t = self.order(target)
        w = self._inverse*_integer_matrix(grid, self.n)
        d = dict(certificate.distances)
        boundary = {r.order: r for r in certificate.boundary}
        if (len(d) != len(certificate.distances) or
                len(boundary) != len(certificate.boundary) or
                d.get(self.start) != 0 or d.keys() & boundary.keys()):
            return False
        for s, k in d.items():
            if (self.order(s) != s or type(k) is not int or k < 0 or
                    (k == 0 and s != self.start) or self._rejection(s, w, prime)):
                return False
            ns = tuple(_adjacent(s))
            if k and not any(d.get(v) == k-1 for v in ns):
                return False
            if any(v not in d and v not in boundary for v in ns):
                return False
            if any(abs(d[v]-k) > 1 for v in ns if v in d):
                return False
        for s, r in boundary.items():
            if not any(v in d for v in _adjacent(self.order(s))):
                return False
            if not (type(r.row) is int and type(r.generator) is int and
                    0 <= r.row < self.n and 0 <= r.generator < w.cols):
                return False
            x = Fraction((self.chart(s)*w)[r.row,r.generator])
            if x != r.value or not _bad(x, prime):
                return False
        p = certificate.path
        if t not in d:
            return not p
        return (bool(p) and p[0] == self.start and p[-1] == t and
                len(p) == d[t]+1 and all(d.get(s) == i for i,s in enumerate(p)) and
                all(v in _adjacent(u) for u,v in zip(p,p[1:])))

    def local_route(self, target, grid, prime):
        """At a prime, sort both endpoints to the same valuation order.

        No graph search. Returns None iff the target is not locally integral.
        """
        _prime(prime)
        if prime is None:
            raise ValueError("a prime is required")
        t = self.order(target)
        if self.rejection(t, grid, prime):
            return None
        keys = [(_valuation(o, prime), i) for i,o in enumerate(self.odds)]

        def sort(s):
            path = [s]
            while True:
                k = next((i for i in range(self.n-1) if keys[s[i]] > keys[s[i+1]]), None)
                if k is None:
                    return path
                s = s[:k]+s[k:k+2][::-1]+s[k+2:]
                path.append(s)

        return tuple(sort(self.start)+sort(t)[-2::-1])

    def path_domain(self, path):
        p = tuple(map(self.order, path))
        if not p or p[0] != self.start or any(v not in _adjacent(u) for u,v in zip(p,p[1:])):
            raise ValueError("expected a path from the initial order")
        rows = [r for s in p for r in _rows(self.transport(s))]
        return hermite_normal_form(Matrix(_domain(self.n, rows)))

    def endpoint_domain(self, target):
        return hermite_normal_form(Matrix(_domain(self.n, _rows(self.transport(target)))))

    def endpoint_cover(self, target):
        """Construct routes whose domain sum is the entire endpoint domain.

        One valuation-sort path per prime dividing the relative all-path
        index suffices. Factorization is not claimed to be polynomial.
        The final integer HNF equality is independently checkable.
        """
        t = self.order(target)
        e = self.endpoint_domain(t)
        common = Matrix(common_domain(self.poles))
        relative_index = int(abs(common.det()/e.det()))
        primes = tuple(factorint(relative_index))
        if primes:
            paths = tuple(dict.fromkeys(self.local_route(t,e,int(p)) for p in primes))
        else:
            # Every path has the endpoint domain; any permutation sorting path works.
            paths = (self.local_route(t,e,2),)
        bases = tuple(self.path_domain(path) for path in paths)
        if hermite_normal_form(Matrix.hstack(*bases)) != e:
            raise ArithmeticError("endpoint cover failed the exact lattice-sum test")
        return tuple(DomainRoute(path, tuple(tuple(map(int,r)) for r in b.tolist()))
                     for path,b in zip(paths,bases))

    def partial(self, path):
        p = tuple(path)
        b = self.path_domain(p)
        return PartialTransport(_rows(self.transport(p[-1])),_rows(b))

    def reachable_grid(self, horizon, *, integral_history=False, external_history=False):
        """Integer terminal states reached from zero by integer inputs.

        Optionally require all internal states or all external outputs to
        be integral at every tick. Terminal integrality is always imposed.
        The returned columns generate the group; they need not be independent.
        """
        if type(horizon) is not int or horizon < 0:
            raise ValueError("expected a nonnegative horizon")
        if horizon == 0:
            return Matrix.zeros(self.n, 0)
        circuit = self.equation(self.start)
        runs = [circuit.run({"x": tuple(int(i == j) for i in range(horizon))})
                for j in range(horizon)]
        states = tuple(f"s{i}" for i in self.start)
        terminal = Matrix([[run[s][-1] for run in runs] for s in states])
        rows = list(_rows(terminal))
        observed = states if integral_history else circuit.outputs if external_history else ()
        rows.extend(tuple(run[s][i] for run in runs) for i in range(horizon) for s in observed)
        return terminal*Matrix(_domain(horizon, rows))

    def frontier(self, target):
        """All nondominated (domain inclusion, swap count) labels at target.

        This is exact finite search, not a polynomial algorithm. A basis is
        canonical column HNF; equal index is not used as equality.
        """
        t = self.order(target)
        identity = eye(self.n)
        labels = {self.start: [(identity, (self.start,))]}
        todo = deque([(identity, (self.start,))])
        tests = {}
        while todo:
            b,p = todo.popleft()
            u = p[-1]
            if not any(b == c and p == q for c,q in labels[u]):
                continue
            if u == t:
                continue  # going past target can only worsen a label
            for v in _adjacent(u):
                if v not in tests:
                    tests[v] = _rows(self.transport(v))
                # Intersect the current grid with the new tests in its coordinates.
                z = Matrix(tests[v])*b
                c = hermite_normal_form(b*Matrix(_domain(self.n, _rows(z))))
                q = p+(v,)
                old = labels.setdefault(v, [])
                if any(len(r) <= len(q) and _inside(c,a) for a,r in old):
                    continue
                old[:] = [(a,r) for a,r in old
                          if not (len(q) <= len(r) and _inside(a,c))]
                old.append((c,q))
                todo.append((c,q))
        return tuple(sorted((DomainRoute(p, tuple(tuple(map(int,r)) for r in b.tolist()))
                             for b,p in labels[t]), key=lambda r: (r.index,len(r.path),r.path)))

    def minimum_peak(self, target, grid):
        """Minimize the largest denominator-clearing multiplier at any vertex.

        The vertex weight is the least positive d with d M L integral
        (the exponent of the finite fractional image). It is independent of
        the chosen generators, but is not an index. Returns (peak, path).
        """
        t = self.order(target)
        w = self._inverse*_integer_matrix(grid, self.n)
        from heapq import heappop, heappush

        def weight(s):
            return lcm(*(Fraction(x).denominator for x in self.chart(s)*w))

        best = {self.start: 1}
        heap = [(1,self.start)]
        while heap:
            cost,u = heappop(heap)
            if cost != best[u]:
                continue
            if u == t:
                break
            for v in _adjacent(u):
                c = max(cost,weight(v))
                if v not in best or c < best[v]:
                    best[v] = c
                    heappush(heap,(c,v))
        # A separate BFS at the optimal threshold resolves the secondary objective.
        threshold = best[t]
        paths = {self.start: (self.start,)}
        todo = deque([self.start])
        while t not in paths:
            u = todo.popleft()
            for v in _adjacent(u):
                if v not in paths and weight(v) <= threshold:
                    paths[v] = paths[u]+(v,)
                    todo.append(v)
        return threshold, paths[t]


def main():
    f = Fraction
    problem = ArithmeticRewrites((f(2,3),f(3,4),f(10,11)))
    grid = problem.grid_from_chart((0,f(1,2),f(1,12)))
    target = (2,1,0)
    proof = problem.route(target,grid)
    assert problem.verify(target,grid,proof)
    print("Endpoint integral:", problem.rejection(target,grid) is None)
    print("Global path:", proof.path)
    print("Local paths:", [problem.local_route(target,grid,p) for p in (2,3)])
    print("Pareto indices:", [r.index for r in problem.frontier(target)])


if __name__ == "__main__":
    main()
