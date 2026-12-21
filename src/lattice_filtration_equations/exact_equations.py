"""XXVIII: repeated products and shared exact equations.

Finite lifted ideal constraints. Search is bounded by an explicit node
budget; partial results are never labelled complete or globally minimal.
"""
from dataclasses import dataclass

from .categorical_foundations import State,subsets
from .categorical_completion import KaroubiArrow,rectangle
from .hom_enrichment import ZeroArrow,dependencies
from .simultaneous_equations import (
    Unknown,ProductBound,PRESENT,generator_keys,compile_pair,
)


def square_interval(h):
    """Return least and greatest square roots, or None if no root exists.

    The interval is in the typed endomorphism hom, including formal zero.
    Every element of the interval is a root, not just its endpoints.
    """
    if h.source!=h.target:
        raise ValueError("Square requires an endomorphism")
    if h.ordinary is None:
        return h,h
    s,e = h.ordinary.state,h.source.state
    cross = rectangle(s.sources,s.sinks)
    if not cross<=s.edges:
        return None
    necessary = ((s.edges-cross)|e.edges|rectangle(e.sources,s.sinks)
                 |rectangle(s.sources,e.sinks))
    m = ZeroArrow.lift(KaroubiArrow(h.source,h.target,
                      State(s.sinks,s.sources,necessary,s.passes)))
    if m.then(m)!=h or h.then(h)!=h:
        raise AssertionError("Square root interval failed actual replay")
    return m,h


@dataclass(frozen=True)
class Equation:
    left: int | ZeroArrow
    right: int | ZeroArrow
    bound: ZeroArrow
    exact: bool = True


@dataclass(frozen=True)
class SearchResult:
    solutions: tuple
    nodes: int
    complete: bool

    def extrema(self,*,minimal=False):
        if not self.complete:
            raise ValueError("Incomplete search cannot certify global extrema")
        def leq(x,y):
            return all(a.leq(b) for a,b in zip(x,y))
        return tuple(x for x in self.solutions
                     if not any(x!=y and (leq(y,x) if minimal else leq(x,y))
                                for y in self.solutions))


@dataclass(frozen=True)
class ExactSystem:
    variables: tuple
    constraints: tuple

    def _type(self,x):
        if type(x) is int:
            if not 0<=x<len(self.variables):
                raise ValueError("Unknown index")
            v = self.variables[x]
            return v.source,v.target
        if not isinstance(x,ZeroArrow):
            raise ValueError("Expected fixed arrow or variable")
        return x.source,x.target

    def __post_init__(self):
        for c in self.constraints:
            a,b = self._type(c.left),self._type(c.right)
            if a[1]!=b[0] or (a[0],b[1])!=(c.bound.source,c.bound.target):
                raise ValueError("Incompatible product type")

    @staticmethod
    def _value(x,values):
        return values[x] if type(x) is int else x

    def check(self,values):
        if len(values)!=len(self.variables):
            raise ValueError("Wrong assignment length")
        for v,x in zip(self.variables,values):
            lo,hi = v.interval()
            if not lo.leq(x) or not x.leq(hi):
                return False
        for c in self.constraints:
            p = self._value(c.left,values).then(self._value(c.right,values))
            if not (p==c.bound if c.exact else p.leq(c.bound)):
                return False
        return True

    def compile(self):
        intervals = tuple(v.interval() for v in self.variables)
        caps = tuple(h for _,h in intervals)
        atoms = frozenset((i,k) for i,h in enumerate(caps) for k in generator_keys(h))
        required = frozenset((i,k) for i,(l,_) in enumerate(intervals)
                             for k in generator_keys(l))
        rules = set()
        for i,v in enumerate(self.variables):
            d = dependencies(v.source,v.target)
            rules.update(((i,k),(i,PRESENT)) for j,k in atoms if i==j and k!=PRESENT)
            rules.update(((i,k),(i,l)) for k,l in d.rules if (i,k) in atoms)
        conflicts,clauses = [],[]
        def cap(x):
            return caps[x] if type(x) is int else x
        def term(x,k,y,l):
            # Fixed generators are true, repeated occurrences collapse
            # to the same atom (including a one-atom diagonal conflict).
            return frozenset([(x,k)] if type(x) is int else []) | frozenset(
                             [(y,l)] if type(y) is int else [])
        for j,c in enumerate(self.constraints):
            plan = compile_pair(cap(c.left),cap(c.right),c.bound)
            conflicts.extend((j,term(c.left,k,c.right,l),missing)
                             for k,l,missing in plan.conflicts)
            if c.exact:
                clauses.extend((j,out,frozenset(term(c.left,k,c.right,l) for k,l in pairs))
                               for out,pairs in plan.clauses)
        return Formula(self,atoms,required,frozenset(rules),tuple(conflicts),tuple(clauses))


@dataclass(frozen=True)
class Formula:
    system: ExactSystem
    atoms: frozenset
    required: frozenset
    rules: frozenset
    conflicts: tuple
    clauses: tuple

    def propagate(self,yes=(),no=()):
        """Closure with a replayable reason for each inferred or failed fact.

        Return (selected,excluded,trace,contradiction). Reasons name
        prerequisite, conflict or output-cover and the source witness.
        """
        y,n = set(yes)|self.required,set(no)
        trace = []
        def add(dst,items,reason):
            for a in items-dst:
                dst.add(a)
                trace.append((a,reason))
        while True:
            size = len(y)+len(n)
            if not y<=self.atoms or not n<=self.atoms or y&n:
                return frozenset(y),frozenset(n),tuple(trace),("inconsistent bits",y&n or y-self.atoms or n-self.atoms)
            for a,b in self.rules:
                if a in y:
                    add(y,{b},("prerequisite",a,b))
                if b in n:
                    add(n,{a},("excluded prerequisite",a,b))
            for j,term,missing in self.conflicts:
                if term<=y:
                    return frozenset(y),frozenset(n),tuple(trace),("conflict",j,term,missing)
                remaining = term-y
                if len(remaining)==1:
                    add(n,remaining,("conflict",j,term,missing))
            for j,out,terms in self.clauses:
                live = [t for t in terms if not t&n]
                if not live:
                    return frozenset(y),frozenset(n),tuple(trace),("uncovered output",j,out)
                common = set.intersection(*(set(t) for t in live))
                add(y,common,("required output",j,out))
            if size==len(y)+len(n):
                return frozenset(y),frozenset(n),tuple(trace),None

    def decode(self,selected):
        """Decode a finite iterable of selected atoms across all variables."""
        selected = tuple(selected)
        values = []
        for i,v in enumerate(self.system.variables):
            ks = frozenset(k for j,k in selected if j==i)
            if PRESENT not in ks:
                if ks:
                    raise ValueError("Missing ordinary presence")
                values.append(ZeroArrow(v.source,v.target))
            else:
                d = dependencies(v.source,v.target)
                values.append(ZeroArrow.lift(d.arrow(ks-{PRESENT})))
        return tuple(values)

    def search(self,*,budget=10000,positive=(),negative=()):
        """Enumerate all solutions when complete, otherwise a partial sample."""
        if type(budget) is not int or budget<0:
            raise ValueError("Expected nonnegative integer budget")
        stack = [(frozenset(positive),frozenset(negative))]
        solutions,nodes = [],0
        while stack and nodes<budget:
            y,n = stack.pop()
            nodes += 1
            y,n,_,bad = self.propagate(y,n)
            if bad is not None:
                continue
            undecided = self.atoms-y-n
            if not undecided:
                values = self.decode(y)
                if not self.system.check(values):
                    raise AssertionError("Boolean solution failed actual replay")
                solutions.append(values)
                continue
            # Deterministic ordering for ordinary string-labelled examples.
            a = min(undecided,key=repr)
            stack.append((y,n|{a}))
            stack.append((y|{a},n))
        return SearchResult(tuple(solutions),nodes,not stack)

    def maximize_upper(self,positive=(),negative=()):
        """Greedily extend a dependency-closed least feasible observation.

        Only upper constraints: a rejected addition cannot become
        feasible after more selections. Return a maximal, not greatest,
        assignment among those respecting the observations.
        """
        if self.clauses:
            raise ValueError("Exact covers require search")
        y,n,_,bad = self.propagate(positive,negative)
        if bad is not None:
            return None
        for a in sorted(self.atoms,key=repr):
            if a in y or a in n:
                continue
            yy,nn,_,bad = self.propagate(y|{a},n)
            if bad is None:
                y,n = yy,nn
            else:
                n = n|{a}
        values = self.decode(y)
        if not self.system.check(values):
            raise AssertionError("Maximal assignment failed actual replay")
        return values
