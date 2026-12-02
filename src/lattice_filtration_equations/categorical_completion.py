"""XXIII: idempotents, Karoubi completion and edge-set cospans.

All state products use the actual upstream expression algebra through
Frame.tensor. The cospan model is independent: its composition is the
pushout (union) in the inclusion poset of edge sets.
"""
from dataclasses import dataclass
from itertools import product

from .categorical_foundations import Frame, State, BoundaryArrow, subsets


def rectangle(s,t):
    return frozenset(product(s,t))


def idempotent(state):
    """Closed formula, valid for either balanced pass-through flag."""
    return rectangle(state.sources,state.sinks)<=state.edges


def least_idempotent(frame,term):
    """The actual square is the least idempotent refinement."""
    s = frame.state(term)
    square = frame.tensor(term,term)
    target = frame.state(square)
    if target!=State(s.sinks,s.sources,s.edges|rectangle(s.sources,s.sinks),s.passes):
        raise AssertionError("Unexpected square")
    if not idempotent(target) or not s.leq(target):
        raise AssertionError("Idempotent closure failed")
    return square


@dataclass(frozen=True)
class KaroubiObject:
    frame: Frame
    state: State

    def __post_init__(self):
        self.frame._validate(self.state)
        if not idempotent(self.state):
            raise ValueError("Karoubi object must be idempotent")
        term = self.frame.term(self.state)
        if self.frame.state(self.frame.tensor(term,term))!=self.state:
            raise AssertionError("Actual square not idempotent")

    @property
    def identity(self):
        return KaroubiArrow(self,self,self.state)


@dataclass(frozen=True)
class KaroubiArrow:
    source: KaroubiObject
    target: KaroubiObject
    state: State

    def __post_init__(self):
        a,b = self.source,self.target
        f = a.frame
        if b.frame is not f:
            raise ValueError("Incompatible frames")
        f._validate(self.state)
        if not arrow_condition(a.state,b.state,self.state):
            raise ValueError("Not a Karoubi arrow")
        m = f.term(self.state)
        if (f.state(f.tensor(f.term(a.state),m))!=self.state
                or f.state(f.tensor(m,f.term(b.state)))!=self.state):
            raise AssertionError("Karoubi fixed point failed")

    @property
    def term(self):
        return self.source.frame.term(self.state)

    def then(self,other):
        if self.target!=other.source:
            raise ValueError("Karoubi objects do not match")
        f = self.source.frame
        return KaroubiArrow(self.source,other.target,
                            f.state(f.tensor(self.term,other.term)))


def arrow_condition(a,b,m):
    """Explicit hom characterization, without multiplying expressions."""
    return (m.passes<=a.passes and m.passes<=b.passes
            and a.sinks<=m.sinks and b.sources<=m.sources
            and (a.passes or m.sinks==a.sinks)
            and (b.passes or m.sources==b.sources)
            and (not m.passes or (a.sources<=m.sources and b.sinks<=m.sinks))
            and (a.edges|b.edges|rectangle(a.sources,m.sinks)
                 |rectangle(m.sources,b.sinks))<=m.edges)


def isomorphic(a,b):
    """Complete isomorphism criterion for balanced monoid idempotents."""
    if a.frame is not b.frame:
        return False
    s,t = a.state,b.state
    return (s.edges==t.edges and s.passes==t.passes
            and (not s.passes or (s.sinks==t.sinks and s.sources==t.sources)))


def iso_pair(a,b):
    if not isomorphic(a,b):
        raise ValueError("Idempotents are not isomorphic")
    s,t = a.state,b.state
    m = KaroubiArrow(a,b,State(s.sinks,t.sources,s.edges,s.passes))
    n = KaroubiArrow(b,a,State(t.sinks,s.sources,s.edges,s.passes))
    if m.then(n)!=a.identity or n.then(m)!=b.identity:
        raise AssertionError("Isomorphism equations failed")
    return m,n


def split_karoubi(endo):
    """Split an idempotent endomorphism at its own underlying state."""
    if endo.source!=endo.target or endo.then(endo)!=endo:
        raise ValueError("Expected idempotent endomorphism")
    obj = KaroubiObject(endo.source.frame,endo.state)
    a = KaroubiArrow(endo.source,obj,endo.state)
    b = KaroubiArrow(obj,endo.source,endo.state)
    if a.then(b)!=endo or b.then(a)!=obj.identity:
        raise AssertionError("Splitting equations failed")
    return a,b


def boundary_split(endo):
    """Exact splitting criterion in the original clique boundary category.

    Return None when the idempotent has no splitting in that category.
    """
    if endo.source!=endo.target:
        raise ValueError("Expected boundary endomorphism")
    f = endo.frame
    e = endo.state.edges
    b = frozenset(u for u in f.labels if (u,u) in e)
    if e!=rectangle(b,b):
        return None
    a = endo.source
    r = f.arrow(f.term(State(a,b,e)))
    s = f.arrow(f.term(State(b,a,e)))
    if r.then(s)!=endo or s.then(r)!=f.boundary_identity(b):
        raise AssertionError("Boundary splitting failed")
    return r,s


def _edge_set(frame,e):
    if type(e) is not frozenset or not e<=rectangle(frame.universe,frame.universe):
        raise ValueError("Expected edge set in fixed frame")


@dataclass(frozen=True)
class EdgeCospan:
    """A cospan X -> H <- Y in the edge-inclusion poset.

    Legs are unique inclusions; its apex is its complete data.
    """
    frame: Frame
    source: frozenset
    target: frozenset
    apex: frozenset

    def __post_init__(self):
        for e in (self.source,self.target,self.apex):
            _edge_set(self.frame,e)
        if not self.source|self.target<=self.apex:
            raise ValueError("Cospan legs must be inclusions")

    @classmethod
    def identity(cls,frame,e):
        return cls(frame,e,e,e)

    def then(self,other):
        if self.frame is not other.frame or self.target!=other.source:
            raise ValueError("Cospan boundaries do not match")
        return EdgeCospan(self.frame,self.source,other.target,self.apex|other.apex)

    def tensor(self,other):
        if self.frame is not other.frame:
            raise ValueError("Different frames")
        return EdgeCospan(self.frame,self.source|other.source,
                          self.target|other.target,self.apex|other.apex)

    def dagger(self):
        return EdgeCospan(self.frame,self.target,self.source,self.apex)


def boundary_cospan(arrow):
    return EdgeCospan(arrow.frame,rectangle(arrow.source,arrow.source),
                      rectangle(arrow.target,arrow.target),arrow.state.edges)


def boundary_from_cospan(cospan):
    f = cospan.frame
    a,b = (frozenset(u for u in f.labels if (u,u) in e)
           for e in (cospan.source,cospan.target))
    if rectangle(a,a)!=cospan.source or rectangle(b,b)!=cospan.target:
        raise ValueError("Cospan endpoints are not cliques")
    return f.arrow(f.term(State(a,b,cospan.apex)))


def nonpass_cospan(arrow):
    a,b = arrow.source,arrow.target
    if a.state.passes or b.state.passes:
        raise ValueError("Expected nonpassing Karoubi objects")
    return EdgeCospan(a.frame,a.state.edges,b.state.edges,arrow.state.edges)


def cospan_lift(cospan,a=None,b=None):
    f = cospan.frame
    if a is None:
        a = KaroubiObject(f,State(frozenset(),frozenset(),cospan.source))
    if b is None:
        b = KaroubiObject(f,State(frozenset(),frozenset(),cospan.target))
    if (a.frame is not f or b.frame is not f or a.state.passes or b.state.passes
            or a.state.edges!=cospan.source or b.state.edges!=cospan.target):
        raise ValueError("Incompatible nonpassing objects")
    return KaroubiArrow(a,b,State(a.state.sinks,b.state.sources,cospan.apex))


def edge_cospans(frame,x,y):
    """Explicit finite hom-set; for small-frame verification only."""
    universe = rectangle(frame.universe,frame.universe)
    _edge_set(frame,x); _edge_set(frame,y)
    return tuple(EdgeCospan(frame,x,y,x|y|extra)
                 for extra in subsets(universe-(x|y)))


def cospan_product(frame,x,y):
    """Binary categorical product iff the two objects cover all edges."""
    _edge_set(frame,x); _edge_set(frame,y)
    if x|y!=rectangle(frame.universe,frame.universe):
        return None
    p = x&y
    return (EdgeCospan(frame,p,x,x),EdgeCospan(frame,p,y,y))


def product_mediator(left,right):
    """Unique mediator for the covering-pair product."""
    if left.frame is not right.frame or left.source!=right.source:
        raise ValueError("Not a cone")
    projections = cospan_product(left.frame,left.target,right.target)
    if projections is None:
        raise ValueError("No binary product")
    a,b = projections
    m = EdgeCospan(left.frame,left.source,a.source,left.apex&right.apex)
    if m.then(a)!=left or m.then(b)!=right:
        raise AssertionError("Product mediator failed")
    return m


def compact_cup(frame,e):
    """Self-dual compact structure under union tensor on edge cospans."""
    _edge_set(frame,e)
    return EdgeCospan(frame,frozenset(),e,e)
