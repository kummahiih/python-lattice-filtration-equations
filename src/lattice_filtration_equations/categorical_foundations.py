"""XXII: actual categorical structures in a restricted upstream algebra.

Fixed finite label frame, one connector, ordinary terms, and either
both exposed I ports or neither. Contextual classes form an ordered
monoid; the typed boundary category is a full subcategory of its
Karoubi envelope. No callbacks are executed.
"""
from dataclasses import dataclass
from itertools import product

from category_equations import Category, Identity, Zero, from_operator
from .graph_completion import _edges, _restore_boundary, framed_gram
from .semantics import context_equal
from .transformations import Lattice, LatticeMap


@dataclass(frozen=True)
class State:
    sinks: frozenset
    sources: frozenset
    edges: frozenset
    passes: bool = False

    def leq(self,other):
        return (self.sinks<=other.sinks and self.sources<=other.sources
                and self.edges<=other.edges and self.passes<=other.passes)

    def multiply(self,other):
        """Independent set-model prediction of ordinary multiplication."""
        return State(self.sinks|(other.sinks if self.passes else frozenset()),
                     other.sources|(self.sources if other.passes else frozenset()),
                     self.edges|other.edges|frozenset(product(self.sources,other.sinks)),
                     self.passes and other.passes)


class Frame:
    """A fixed label universe and connector, never a new upstream operator."""
    def __init__(self,labels,connector=None):
        self.labels = tuple(labels)
        self.universe = frozenset(self.labels)
        if len(self.labels)!=len(self.universe) or any(isinstance(v,Category) for v in self.labels):
            raise ValueError("Expected distinct ordinary labels")
        self.connector = connector if connector is not None else (lambda a,b: None)
        self.I,self.O,self.C = from_operator(self.connector)

    def _validate(self,state):
        if (not isinstance(state,State) or type(state.passes) is not bool
                or any(type(s) is not frozenset for s in (state.sinks,state.sources,state.edges))
                or not state.sinks<=self.universe or not state.sources<=self.universe
                or any(not isinstance(e,tuple) or len(e)!=2 or not set(e)<=self.universe
                       for e in state.edges)):
            raise ValueError("State outside fixed frame")
        return state

    def state(self,term):
        if (not isinstance(term,Category) or term.operator is not self.connector
                or term.is_identity() or term.is_zero()
                or type(term) in (Identity,Zero)):
            raise ValueError("Expected ordinary term on fixed connector")
        # A product can inherit its outer operator from the right and its
        # frozen arrows from the left. Check before reducing them to pairs.
        if (term.operations.operator is not self.connector
                or any(edge.operator is not self.connector for edge in term.operations)):
            raise ValueError("Expected all operations on the frame connector")
        def split(ports):
            ordinary = set()
            flag = False
            for v in ports:
                if type(v) is Identity and v.operator is self.connector:
                    flag = True
                elif isinstance(v,Category):
                    raise ValueError("Only ordinary labels or literal I may be ports")
                else:
                    ordinary.add(v)
            return frozenset(ordinary),flag
        s,p = split(term.sinks)
        t,q = split(term.sources)
        if p!=q:
            raise ValueError("Unbalanced identity pass-through")
        edges = _edges(term)
        if any(isinstance(v,Category) for e in edges for v in e):
            raise ValueError("Frozen edges must have ordinary labels")
        return self._validate(State(s,t,edges,p))

    def term(self,state):
        """Every state is realizable by actual C,+,*,-,O expressions."""
        self._validate(state)
        C,I,O = self.C,self.I,self.O
        raw = C()
        for u,v in product(self.labels,repeat=2):
            if (u,v) in state.edges:
                raw = raw+C(u)*C(v)
        s = tuple(u for u in self.labels if u in state.sinks)
        t = tuple(u for u in self.labels if u in state.sources)
        if state.passes:
            s,t = s+(I,),t+(I,)
        target = C(*s)*O+O*C(*t)
        result = _restore_boundary(raw,target)
        if self.state(result)!=state:
            raise AssertionError("State realization failed")
        return result

    @property
    def unit(self):
        # Ordinary C(I), not the literal I with specialized dispatch.
        return self.C(self.I)

    @property
    def bottom(self):
        return self.C()

    def tensor(self,a,b):
        x,y = self.state(a),self.state(b)
        result = a*b
        if self.state(result)!=x.multiply(y):
            raise AssertionError("Upstream multiplication differs from set model")
        return result

    def join(self,a,b):
        self.state(a); self.state(b)
        result = a+b
        self.state(result)
        return result

    def meet(self,a,b):
        self.state(a); self.state(b)
        result = a-(a-b)
        self.state(result)
        return result

    def inclusion(self,a,b):
        return Inclusion(self,self.state(a),self.state(b))

    def arrow(self,term):
        return BoundaryArrow(self,self.state(term))

    def boundary_identity(self,labels):
        labels = frozenset(labels)
        if not labels<=self.universe:
            raise ValueError("Unknown boundary labels")
        c = self.C(*(u for u in self.labels if u in labels))
        return self.arrow(self.tensor(c,c))

    def relabel(self,term,images):
        return Relabeling(self,self.state(term),tuple(images))

    def lattice(self,state,regularizer=1):
        self._validate(state)
        # Fixed square frame keeps even isolated labels/zero rows.
        if not self.labels:
            raise ValueError("Positive lattice rank required")
        g = framed_gram(self.term(state),self.labels,self.labels,regularizer)
        return Lattice("framed incidence",g)


@dataclass(frozen=True)
class Inclusion:
    """Unique morphism in the thin category of contextual refinements."""
    frame: Frame
    source: State
    target: State

    def __post_init__(self):
        self.frame._validate(self.source); self.frame._validate(self.target)
        if not self.source.leq(self.target):
            raise ValueError("Not a componentwise inclusion")

    def then(self,other):
        if self.frame is not other.frame or self.target!=other.source:
            raise ValueError("Incompatible refinement morphisms")
        return Inclusion(self.frame,self.source,other.target)

    def tensor(self,other):
        if self.frame is not other.frame:
            raise ValueError("Incompatible frames")
        f = self.frame
        a = f.tensor(f.term(self.source),f.term(other.source))
        b = f.tensor(f.term(self.target),f.term(other.target))
        return f.inclusion(a,b)


@dataclass(frozen=True)
class BoundaryArrow:
    """A -> B in the clique-saturated typed category.

    Sinks are the left/input boundary, sources the right/output
    boundary (the upstream naming convention). Composition is first
    self then other, using the original category multiplication.
    """
    frame: Frame
    state: State

    def __post_init__(self):
        s = self.frame._validate(self.state)
        if (s.passes or not frozenset(product(s.sinks,repeat=2))<=s.edges
                or not frozenset(product(s.sources,repeat=2))<=s.edges):
            raise ValueError("Typed arrow requires both boundary cliques and no I ports")

    @property
    def source(self):
        return self.state.sinks

    @property
    def target(self):
        return self.state.sources

    @property
    def term(self):
        return self.frame.term(self.state)

    def then(self,other):
        if self.frame is not other.frame or self.target!=other.source:
            raise ValueError("Typed boundaries must match")
        out = self.frame.arrow(self.frame.tensor(self.term,other.term))
        if (out.source!=self.source or out.target!=other.target
                or out.state.edges!=self.state.edges|other.state.edges):
            raise AssertionError("Boundary composition must be exact edge union")
        return out


@dataclass(frozen=True)
class Relabeling:
    """Arrow of the action groupoid of label permutations on states."""
    frame: Frame
    source: State
    images: tuple

    def __post_init__(self):
        self.frame._validate(self.source)
        if (type(self.images) is not tuple or len(self.images)!=len(self.frame.labels)
                or frozenset(self.images)!=self.frame.universe):
            raise ValueError("Expected a permutation of the fixed universe")

    @property
    def target(self):
        p = dict(zip(self.frame.labels,self.images))
        s = self.source
        return State(frozenset(p[u] for u in s.sinks),
                     frozenset(p[u] for u in s.sources),
                     frozenset((p[u],p[v]) for u,v in s.edges),s.passes)

    def then(self,other):
        if self.frame is not other.frame or self.target!=other.source:
            raise ValueError("Incompatible relabelings")
        q = dict(zip(self.frame.labels,other.images))
        return Relabeling(self.frame,self.source,tuple(q[u] for u in self.images))

    def inverse(self):
        p = dict(zip(self.images,self.frame.labels))
        return Relabeling(self.frame,self.target,tuple(p[u] for u in self.frame.labels))

    def lattice_map(self,regularizer=1):
        """Exact covariant Gram functor on the relabeling groupoid."""
        f = self.frame
        matrix = tuple(tuple(int(u==v) for v in self.images) for u in f.labels)
        out = LatticeMap(f.lattice(self.source,regularizer),
                         f.lattice(self.target,regularizer),matrix)
        if not out.is_isometric_isomorphism:
            raise AssertionError("Relabeling must induce a unimodular isometry")
        return out


def subsets(labels):
    labels = tuple(labels)
    return tuple(frozenset(u for u,b in zip(labels,bits) if b)
                 for bits in product((False,True),repeat=len(labels)))


def finite_states(frame):
    """Exhaustive finite test universe; deliberately exponential."""
    for s,t,e,p in product(subsets(frame.labels),subsets(frame.labels),
                           subsets(product(frame.labels,repeat=2)),(False,True)):
        yield State(s,t,e,p)


def associativity_obstruction(frame,x,y):
    """Ordinary terms can fail associativity when the middle I is asymmetric."""
    a,b,c = frame.C(x),frame.C(frame.I)*frame.O,frame.C(y)
    return (a*b)*c,a*(b*c)


def check_completion_arrow(frame,program):
    """A verified deduction is a refinement arrow, not an equality rewrite."""
    if program.status!="verified" or not program.verify():
        raise ValueError("Expected a complete verified deduction")
    return frame.inclusion(program.observation.term,program.result)


def same_class(frame,a,b):
    """Independent contextual comparison of two accepted representatives."""
    return frame.state(a)==frame.state(b) and context_equal(a,b)
