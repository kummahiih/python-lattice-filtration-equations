"""XXV: dependency ideals and formal zero completion of typed homs.

The ordinary operations still go through Frame and KaroubiArrow.
A formal zero has no underlying upstream category term.
"""
from dataclasses import dataclass
from itertools import product

from .categorical_foundations import State,subsets
from .categorical_completion import KaroubiArrow,rectangle

PASS = ("pass",)


def bits(s):
    return frozenset([("left",x) for x in s.sinks]
                     + [("right",x) for x in s.sources]
                     + [("edge",u,v) for u,v in s.edges]
                     + ([PASS] if s.passes else []))


def state(bs):
    return State(frozenset(b[1] for b in bs if b[0]=="left"),
                 frozenset(b[1] for b in bs if b[0]=="right"),
                 frozenset(b[1:] for b in bs if b[0]=="edge"),PASS in bs)


@dataclass(frozen=True)
class Dependencies:
    """Optional bits with prerequisites ordered below their triggers.

    The direct rules have ranks pass > boundary > edge. Forced true
    and forced false bits are removed, leaving a DAG, not a preorder.
    """
    source: object
    target: object
    forced: frozenset
    forbidden: frozenset
    optional: frozenset
    rules: frozenset

    def ideal(self,m):
        if m.source!=self.source or m.target!=self.target:
            raise ValueError("Wrong typed hom")
        bs = bits(m.state)-self.forced
        if not self.is_ideal(bs):
            raise AssertionError("Arrow violates dependencies")
        return bs

    def is_ideal(self,bs):
        return bs<=self.optional and all(x not in bs or y in bs for x,y in self.rules)

    def decode_state(self,bs):
        if not self.is_ideal(bs):
            raise ValueError("Not a dependency ideal")
        return state(self.forced|bs)

    def arrow(self,bs):
        return KaroubiArrow(self.source,self.target,self.decode_state(bs))

    def ideals(self):
        # Exponential reference enumeration, not an optimization claim.
        return (bs for bs in subsets(self.optional) if self.is_ideal(bs))

    def principal(self,x):
        if x not in self.optional:
            raise ValueError("Not an optional bit")
        out = {x}
        while True:
            new = out|{v for u,v in self.rules if u in out}
            if out==new:
                return frozenset(out)
            out = new

    def least_with(self,positive=(),negative=()):
        """Least arrow satisfying named positive/negative observations.

        Return None on contradiction, not an ordinary or formal zero.
        Unknown bits are a malformed request, not an infeasible one.
        """
        yes,no = frozenset(positive),frozenset(negative)
        if not yes|no<=self.forced|self.forbidden|self.optional:
            raise ValueError("Unknown observation bit")
        if yes&self.forbidden or no&self.forced:
            return None
        chosen = frozenset()
        for x in yes&self.optional:
            chosen |= self.principal(x)
        if chosen&no:
            return None
        return self.arrow(chosen)


def dependencies(a,b):
    if a.frame is not b.frame:
        raise ValueError("Incompatible frames")
    s,t,V = a.state,b.state,a.frame.universe
    all_bits = bits(State(V,V,rectangle(V,V),True))
    # Idempotence ensures the minimal boundary rectangles are already
    # present in the two object edge sets.
    forced = bits(State(s.sinks,t.sources,s.edges|t.edges))
    forbidden = set()
    if not s.passes:
        forbidden.update(("left",x) for x in V-s.sinks)
    if not t.passes:
        forbidden.update(("right",x) for x in V-t.sources)
    if not (s.passes and t.passes):
        forbidden.add(PASS)
    rules = ({(PASS,("left",x)) for x in t.sinks}
             | {(PASS,("right",x)) for x in s.sources}
             | {(("left",x),("edge",u,x)) for u,x in product(s.sources,V)}
             | {(("right",y),("edge",y,v)) for y,v in product(V,t.sinks)})
    optional = all_bits-forced-forbidden
    # Any forced trigger must have a forced consequence, and no
    # allowed trigger can require a forbidden bit.
    assert all(x not in forced or y in forced for x,y in rules)
    assert all(y not in forbidden or x in forbidden for x,y in rules)
    return Dependencies(a,b,forced,frozenset(forbidden),optional,
                        frozenset((x,y) for x,y in rules if x in optional and y in optional))


def _same_hom(a,b):
    if a.source!=b.source or a.target!=b.target:
        raise ValueError("Different typed homs")


def join(a,b):
    _same_hom(a,b)
    f = a.source.frame
    return KaroubiArrow(a.source,a.target,f.state(f.join(a.term,b.term)))


def meet(a,b):
    _same_hom(a,b)
    f = a.source.frame
    return KaroubiArrow(a.source,a.target,f.state(f.meet(a.term,b.term)))


@dataclass(frozen=True)
class ZeroArrow:
    """Free bottom extension: None is new, even if an old bottom exists."""
    source: object
    target: object
    ordinary: KaroubiArrow | None = None

    def __post_init__(self):
        if self.source.frame is not self.target.frame:
            raise ValueError("Incompatible frames")
        if self.ordinary is not None:
            if (self.ordinary.source,self.ordinary.target)!=(self.source,self.target):
                raise ValueError("Wrong typed arrow")

    @classmethod
    def lift(cls,m):
        return cls(m.source,m.target,m)

    @classmethod
    def identity(cls,a):
        return cls.lift(a.identity)

    def leq(self,other):
        _same_hom(self,other)
        return self.ordinary is None or (other.ordinary is not None
                                         and self.ordinary.state.leq(other.ordinary.state))

    def join(self,other):
        _same_hom(self,other)
        if self.ordinary is None:
            return other
        if other.ordinary is None:
            return self
        return ZeroArrow.lift(join(self.ordinary,other.ordinary))

    def then(self,other):
        if self.target!=other.source:
            raise ValueError("Wrong compositional type")
        if self.ordinary is None or other.ordinary is None:
            return ZeroArrow(self.source,other.target)
        return ZeroArrow.lift(self.ordinary.then(other.ordinary))


@dataclass(frozen=True)
class ReesArrow:
    """Different construction: collapse all nonpassing arrows to zero."""
    source: object
    target: object
    passing: KaroubiArrow | None = None

    def __post_init__(self):
        if self.source.frame is not self.target.frame:
            raise ValueError("Incompatible frames")
        if self.passing is not None:
            if (not self.passing.state.passes or
                    (self.passing.source,self.passing.target)!=(self.source,self.target)):
                raise ValueError("Expected passing arrow of the stated type")

    @classmethod
    def quotient(cls,m):
        return cls(m.source,m.target,m if m.state.passes else None)

    @classmethod
    def identity(cls,a):
        return cls.quotient(a.identity)

    def then(self,other):
        if self.target!=other.source:
            raise ValueError("Wrong compositional type")
        if self.passing is None or other.passing is None:
            return ReesArrow(self.source,other.target)
        return ReesArrow.quotient(self.passing.then(other.passing))


@dataclass(frozen=True)
class FlagArrow:
    """The join-preserving ideal quotient, not the Rees quotient."""
    source: object
    target: object
    passes: bool = False

    def __post_init__(self):
        if (self.source.frame is not self.target.frame or type(self.passes) is not bool
                or (self.passes and not (self.source.state.passes and self.target.state.passes))):
            raise ValueError("Invalid flag arrow")

    @classmethod
    def quotient(cls,m):
        return cls(m.source,m.target,m.state.passes)

    @classmethod
    def identity(cls,a):
        return cls(a,a,a.state.passes)

    def join(self,other):
        _same_hom(self,other)
        return FlagArrow(self.source,self.target,self.passes or other.passes)

    def then(self,other):
        if self.target!=other.source:
            raise ValueError("Wrong compositional type")
        return FlagArrow(self.source,other.target,self.passes and other.passes)
