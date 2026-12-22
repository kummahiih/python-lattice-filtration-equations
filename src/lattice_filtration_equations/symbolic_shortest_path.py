"""Small symbolic route search on an explicitly allowed finite lattice graph.

Edge weights are actual Euclidean lengths, not squared lengths or hop counts.
This is graph routing on a lattice, distinct from SVP and CVP.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from itertools import islice
from math import isqrt
from collections.abc import Mapping
from category_equations import Category, from_operator
from sympy import Rational, sqrt
from .transformations import Lattice
from .euclidean_minima import distance_squared


def _radicands(values):
    out = tuple(islice(values,257))
    if len(out)>256 or any(type(q) not in (int,F) or q<0 for q in out):
        raise ValueError("Expected at most 256 nonnegative rational squared lengths")
    return tuple(native_fraction(q) for q in out if q)


def _rational_sqrt(q):
    a,b = isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None


def compare_lengths(left,right,*,max_bits=256):
    """Compare sums of square roots of exact nonnegative rationals.

    Merge terms in the same rational square class to recognize equality;
    distinct square classes have linearly independent square roots over Q.
    Otherwise enclose the nonzero difference using rational dyadic bounds.
    Raise on an unresolved comparison; never decide using floating point.
    """
    if type(max_bits) is not int or not 1<=max_bits<=1024:
        raise ValueError("Expected comparison budget 1 through 1024 bits")
    groups = {}
    for sign,terms in ((1,_radicands(left)),(-1,_radicands(right))):
        for q in terms:
            for p in groups:
                k = _rational_sqrt(q/p)
                if k is not None:
                    groups[p] += sign*k
                    break
            else:
                groups[q] = F(sign)
    groups = {q:c for q,c in groups.items() if c}
    if not groups:
        return 0
    if all(c>0 for c in groups.values()):
        return 1
    if all(c<0 for c in groups.values()):
        return -1
    bits = min(8,max_bits)
    while True:
        scale = 1<<bits
        lo = hi = F(0)
        for q,c in groups.items():
            n = isqrt((q.numerator*scale*scale)//q.denominator)
            a,b = F(n,scale),F(n+1,scale)
            if a*a==q:
                b = a
            if c<0:
                a,b = b,a
            lo += c*a
            hi += c*b
        if lo>0:
            return 1
        if hi<0:
            return -1
        if bits==max_bits:
            raise ValueError("Exact length comparison exceeds precision budget")
        bits = min(2*bits,max_bits)


def length_expression(squares):
    """Human-readable exact symbolic sum (not used as a comparator)."""
    return sum((sqrt(Rational(q.numerator,q.denominator)) for q in _radicands(squares)),Rational(0))


@dataclass(frozen=True)
class SymbolicPathGraph:
    lattice: Lattice
    points: tuple
    edges: tuple

    def __post_init__(self):
        if type(self.lattice) is not Lattice or not 1<=self.lattice.rank<=8:
            raise ValueError("Expected a lattice of rank 1 through 8")
        rows = tuple(islice(self.points,129))
        if not 1<=len(rows)<=128:
            raise ValueError("Expected 1 through 128 named points")
        pts = {}
        for label,point in rows:
            x = tuple(islice(point,self.lattice.rank+1))
            if (type(label) is not str or not label or label in pts
                    or len(x)!=self.lattice.rank or any(type(a) is not int for a in x)):
                raise ValueError("Expected unique ordinary labels and integral lattice coordinates")
            pts[label] = x
        if len(set(pts.values()))!=len(pts):
            raise ValueError("Each named point must have distinct coordinates")
        edges = tuple(tuple(islice(e,3)) for e in islice(self.edges,4097))
        if len(edges)>4096 or any(len(e)!=2 or e[0] not in pts or e[1] not in pts
                                 or e[0]==e[1] for e in edges):
            raise ValueError("Expected assigned non-loop edges within edge budget")
        object.__setattr__(self,"points",tuple(sorted(pts.items())))
        object.__setattr__(self,"edges",tuple(sorted(set(edges))))

    @classmethod
    def from_term(cls,lattice,points,term):
        """Freeze only actual upstream connections; no transitive closure."""
        if not isinstance(points,Mapping):
            raise TypeError("Expected a mapping of names to coefficient points")
        if not isinstance(term,Category) or term.is_identity():
            raise ValueError("Expected an ordinary graph term, not generic identity")
        if not (set(term.sinks)|set(term.sources))<=points.keys():
            raise ValueError("Unassigned exposed graph point")
        edges = ((e.source,e.sink) for e in term.operations)
        return cls(lattice,tuple(islice(points.items(),129)),edges)

    def edge_squares(self):
        points = dict(self.points)
        return {(a,b):distance_squared(self.lattice,points[a],points[b]) for a,b in self.edges}


def _valid_witness_records(records):
    """Require immutable, ordinary string-keyed route records."""
    return (type(records) is tuple
            and all(type(row) is tuple and len(row) == 2
                    and type(row[0]) is str and type(row[1]) is tuple
                    and all(type(v) is str for v in row[1])
                    for row in records))


@dataclass(frozen=True)
class PathCertificate:
    graph: SymbolicPathGraph
    start: str
    goal: str
    witnesses: tuple  # one explicit route from start for each reachable vertex

    @property
    def path(self):
        return dict(self.witnesses).get(self.goal)

    @property
    def squared_edges(self):
        if self.path is None:
            return None
        weights = self.graph.edge_squares()
        return tuple(weights[a,b] for a,b in zip(self.path,self.path[1:]))

    @property
    def length(self):
        q = self.squared_edges
        return None if q is None else length_expression(q)

    def verify(self,*,max_bits=256):
        """Check feasible witness routes and all directed triangle inequalities.

        If d(s)=0 and d(v)<=d(u)+w(u,v), telescoping proves that no route
        from s can cost less than d(v). Witness routes attain these labels.
        Closure of reachable labels also proves unreachable goals.
        """
        try:
            if (type(self.graph) is not SymbolicPathGraph
                    or type(self.start) is not str or type(self.goal) is not str
                    or type(max_bits) is not int or not 1 <= max_bits <= 1024
                    or not _valid_witness_records(self.witnesses)):
                return False
            labels = dict(self.graph.points)
            if self.start not in labels or self.goal not in labels:
                return False
            routes = dict(self.witnesses)
            if len(routes)!=len(self.witnesses) or routes.get(self.start)!=(self.start,):
                return False
            if not routes.keys()<=labels.keys():
                return False
            w = self.graph.edge_squares()
            costs = {}
            for v,path in routes.items():
                if (type(path) is not tuple or not path or len(path)>len(labels)
                        or path[0]!=self.start or path[-1]!=v or len(set(path))!=len(path)):
                    return False
                costs[v] = tuple(w[a,b] for a,b in zip(path,path[1:]))
            for (a,b),q in w.items():
                if a in costs and (b not in costs or
                    compare_lengths(costs[b],costs[a]+(q,),max_bits=max_bits)>0):
                    return False
            return True
        except (ValueError,TypeError,KeyError,AttributeError,ArithmeticError):
            return False


def shortest_path(graph,start,goal,*,max_bits=256):
    """Deterministic Dijkstra search with exact radical-sum comparisons."""
    if type(graph) is not SymbolicPathGraph:
        raise TypeError("Expected a SymbolicPathGraph")
    if type(max_bits) is not int or not 1<=max_bits<=1024:
        raise ValueError("Expected comparison budget 1 through 1024 bits")
    points = dict(graph.points)
    if start not in points or goal not in points:
        raise ValueError("Unknown start or goal")
    outgoing = {v:[] for v in points}
    for (a,b),q in graph.edge_squares().items():
        outgoing[a].append((b,q))
    paths,costs = {start:(start,)},{start:()}
    done = set()
    while True:
        pending = sorted(costs.keys()-done)
        if not pending:
            break
        a = pending[0]
        for b in pending[1:]:
            if compare_lengths(costs[b],costs[a],max_bits=max_bits)<0:
                a = b
        done.add(a)
        for b,q in outgoing[a]:
            if b in done:
                continue
            candidate = costs[a]+(q,)
            if b not in costs or compare_lengths(candidate,costs[b],max_bits=max_bits)<0:
                costs[b] = candidate
                paths[b] = paths[a]+(b,)
    result = PathCertificate(graph,start,goal,tuple(sorted(paths.items())))
    if not result.verify(max_bits=max_bits):
        raise ArithmeticError("Shortest-path certificate failed")
    return result


def examples():
    """Two genuine category equations, each with a square-lattice metric."""
    _,_,C = from_operator(lambda a,b:None)
    L = Lattice("square",((1,0),(0,1)))
    detour = C("S")*C("A")*C("T")+C("S")*C("B")*C("C")*C("T")
    diagonal = C("S")*C("A")*C("T")+C("S")*C("B")*C("T")
    return (
        SymbolicPathGraph.from_term(L,{"S":(0,0),"A":(2,3),"B":(1,0),"C":(3,0),"T":(4,0)},detour),
        SymbolicPathGraph.from_term(L,{"S":(0,0),"A":(2,0),"B":(1,1),"T":(2,2)},diagonal),
    )


def main():
    for graph in examples():
        result = shortest_path(graph,"S","T")
        print(" -> ".join(result.path),":",result.length,"verified:",result.verify())


if __name__=="__main__":
    main()
