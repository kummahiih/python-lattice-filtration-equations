"""XXVII: finite systems of typed upper product inequalities.

Unknowns are indexed, with optional lower/upper bounds. A product can
contain fixed arrows, or two DISTINCT unknowns. No cyclic equality or
repeated-variable product is silently treated as a unary residual.
"""
from dataclasses import dataclass

from .hom_enrichment import ZeroArrow,dependencies,meet,bits
from .residuation import left_factor,right_factor

PRESENT = ("ordinary",)


def top(source,target):
    d = dependencies(source,target)
    return ZeroArrow.lift(d.arrow(d.optional))


def lifted_meet(a,b):
    if (a.source,a.target)!=(b.source,b.target):
        raise ValueError("Different typed homs")
    if a.ordinary is None or b.ordinary is None:
        return ZeroArrow(a.source,a.target)
    return ZeroArrow.lift(meet(a.ordinary,b.ordinary))


@dataclass(frozen=True)
class Unknown:
    source: object
    target: object
    lower: ZeroArrow | None = None
    upper: ZeroArrow | None = None

    def __post_init__(self):
        if self.source.frame is not self.target.frame:
            raise ValueError("Incompatible frames")
        for a in (self.lower,self.upper):
            if a is not None and (a.source,a.target)!=(self.source,self.target):
                raise ValueError("Wrong bound type")

    def interval(self):
        return (self.lower if self.lower is not None else ZeroArrow(self.source,self.target),
                self.upper if self.upper is not None else top(self.source,self.target))


@dataclass(frozen=True)
class ProductBound:
    left: int | ZeroArrow
    right: int | ZeroArrow
    bound: ZeroArrow


@dataclass(frozen=True)
class Restriction:
    constraint: int
    variable: int
    residual: object


@dataclass(frozen=True)
class Obstruction:
    kind: str
    index: int
    actual: ZeroArrow
    bound: ZeroArrow


@dataclass(frozen=True)
class Analysis:
    lower: tuple
    caps: tuple
    projections: tuple | None
    greatest: tuple | None
    restrictions: tuple
    obstruction: Obstruction | None

    @property
    def feasible(self):
        return self.projections is not None


@dataclass(frozen=True)
class System:
    variables: tuple
    constraints: tuple

    def __post_init__(self):
        for c in self.constraints:
            a,b = self._type(c.left),self._type(c.right)
            if a[1]!=b[0] or (a[0],b[1])!=(c.bound.source,c.bound.target):
                raise ValueError("Incompatible product or bound type")
            if type(c.left) is int and c.left==c.right:
                raise ValueError("Repeated unknown in one product is outside this solver")

    def _type(self,operand):
        if type(operand) is int:
            if not 0<=operand<len(self.variables):
                raise ValueError("Unknown variable index")
            v = self.variables[operand]
            return v.source,v.target
        if not isinstance(operand,ZeroArrow):
            raise ValueError("Expected variable index or fixed typed arrow")
        return operand.source,operand.target

    @staticmethod
    def _value(operand,values):
        return values[operand] if type(operand) is int else operand

    def _product(self,c,values):
        return self._value(c.left,values).then(self._value(c.right,values))

    def feasible(self,values):
        if len(values)!=len(self.variables):
            raise ValueError("Wrong assignment length")
        for v,a in zip(self.variables,values):
            if (v.source,v.target)!=(a.source,a.target):
                raise ValueError("Wrong assignment type")
            lo,hi = v.interval()
            if not lo.leq(a) or not a.leq(hi):
                return False
        return all(self._product(c,values).leq(c.bound) for c in self.constraints)

    def _prepare(self):
        intervals = tuple(v.interval() for v in self.variables)
        lower = tuple(a for a,_ in intervals)
        caps = [b for _,b in intervals]
        restrictions = []
        for k,c in enumerate(self.constraints):
            l,r = type(c.left) is int,type(c.right) is int
            if l!=r:
                i,res = ((c.left,left_factor(c.right,c.bound)) if l else
                         (c.right,right_factor(c.left,c.bound)))
                caps[i] = lifted_meet(caps[i],res.factor)
                restrictions.append(Restriction(k,i,res))
        return lower,tuple(caps),tuple(restrictions)

    def _obstruction(self,values,caps):
        for i,(a,b) in enumerate(zip(values,caps)):
            if not a.leq(b):
                return Obstruction("interval",i,a,b)
        for k,c in enumerate(self.constraints):
            actual = self._product(c,values)
            if not actual.leq(c.bound):
                return Obstruction("product",k,actual,c.bound)
        return None

    def _coordinate(self,i,values,caps):
        cap = caps[i]
        for c in self.constraints:
            if type(c.left) is int and type(c.right) is int:
                if c.left==i:
                    cap = lifted_meet(cap,left_factor(values[c.right],c.bound).factor)
                elif c.right==i:
                    cap = lifted_meet(cap,right_factor(values[c.left],c.bound).factor)
        return cap

    def analyze(self):
        """Greatest solution iff the tuple of greatest projections fits.

        A missing projections tuple denotes infeasibility. A missing
        greatest tuple with projections present denotes genuine tradeoffs.
        """
        lower,caps,steps = self._prepare()
        bad = self._obstruction(lower,caps)
        if bad is not None:
            return Analysis(lower,caps,None,None,steps,bad)
        projections = tuple(self._coordinate(i,lower,caps) for i in range(len(lower)))
        bad = self._obstruction(projections,caps)
        return Analysis(lower,caps,projections,projections if bad is None else None,steps,bad)

    def maximize(self,seed=None,order=None):
        """One coordinate sweep from a feasible seed yields a maximal tuple.

        The order may affect the result. This is not a greatest-solution
        algorithm in the presence of coupled unknowns.
        """
        a = self.analyze()
        if not a.feasible:
            raise ValueError("System infeasible")
        values = list(a.lower if seed is None else seed)
        if not self.feasible(values):
            raise ValueError("Seed must be feasible")
        order = tuple(range(len(values))) if order is None else tuple(order)
        if sorted(order)!=list(range(len(values))):
            raise ValueError("Expected a permutation of variable indices")
        for i in order:
            new = self._coordinate(i,values,a.caps)
            if not values[i].leq(new):
                raise AssertionError("Feasible update cannot decrease")
            values[i] = new
            if not self.feasible(values):
                raise AssertionError("Residual update must preserve feasibility")
        if any(self._coordinate(i,values,a.caps)!=v for i,v in enumerate(values)):
            raise AssertionError("One sweep did not reach coordinate maximality")
        return tuple(values)


def generator_keys(a):
    """The formal bottom is the empty ideal; ordinary arrows include PRESENT."""
    if a.ordinary is None:
        return frozenset()
    d = dependencies(a.source,a.target)
    return d.ideal(a.ordinary)|{PRESENT}


def generators(cap):
    """Principal generators beneath a typed cap, including ordinary least."""
    if cap.ordinary is None:
        return {}
    d = dependencies(cap.source,cap.target)
    return {k:ZeroArrow.lift(d.arrow(frozenset() if k==PRESENT else d.principal(k)))
            for k in generator_keys(cap)}


def output_bits(a):
    return (frozenset() if a.ordinary is None else bits(a.ordinary.state)|{PRESENT})


@dataclass(frozen=True)
class PairPlan:
    left: ZeroArrow
    right: ZeroArrow
    bound: ZeroArrow
    # (left generator, right generator, forbidden output bits)
    conflicts: frozenset
    # (required output bit, supporting pairs of generators)
    clauses: frozenset

    def check(self,a,b,*,exact=False):
        if not a.leq(self.left) or not b.leq(self.right):
            return False
        x,y = generator_keys(a),generator_keys(b)
        if any(k in x and l in y for k,l,_ in self.conflicts):
            return False
        return not exact or all(any(k in x and l in y for k,l in pairs)
                                for _,pairs in self.clauses)


def compile_pair(left,right,bound):
    """Bipartite generator conflicts plus exact output-cover clauses.

    Actual category products of the generators establish the output
    support. Empty generator sets represent the genuine formal zero.
    """
    if left.target!=right.source or (left.source,right.target)!=(bound.source,bound.target):
        raise ValueError("Wrong product type")
    want = output_bits(bound)
    conflicts,cover = set(),{v:set() for v in want}
    for k,a in generators(left).items():
        for l,b in generators(right).items():
            out = output_bits(a.then(b))
            missing = out-want
            if missing:
                conflicts.add((k,l,missing))
            else:
                for v in out:
                    cover[v].add((k,l))
    return PairPlan(left,right,bound,frozenset(conflicts),
                    frozenset((v,frozenset(pairs)) for v,pairs in cover.items()))
