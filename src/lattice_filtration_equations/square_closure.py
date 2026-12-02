"""XXIX: square closure on individual typed endomorphism quantales."""
from .categorical_completion import rectangle, KaroubiArrow
from .categorical_foundations import State
from .hom_enrichment import ZeroArrow


def square(x):
    if x.source != x.target:
        raise ValueError("Expected endomorphism")
    return x.then(x)


def _parallel(a,b):
    if a.source != a.target or b.source != b.target or a.source != b.source:
        raise ValueError("Expected endomorphisms at the same object")


def cross_join_defect(a,b):
    """Precisely the edges in j(a+b) but not j(a)+j(b)."""
    _parallel(a,b)
    if a.ordinary is None or b.ordinary is None:
        return frozenset()
    x,y = a.ordinary.state,b.ordinary.state
    return (rectangle(x.sources,y.sinks)|rectangle(y.sources,x.sinks)) - (
        x.edges|y.edges|rectangle(x.sources,x.sinks)|rectangle(y.sources,y.sinks))


def nucleus_defect(a,b):
    """Edges in j(a)*j(b) missing from j(a*b); empty iff compatible."""
    _parallel(a,b)
    if a.ordinary is None or b.ordinary is None:
        return frozenset()
    x,y = a.ordinary.state,b.ordinary.state
    s = x.sinks|(y.sinks if x.passes else frozenset())
    t = y.sources|(x.sources if y.passes else frozenset())
    return (rectangle(x.sources,x.sinks)|rectangle(y.sources,y.sinks)) - (
        x.edges|y.edges|rectangle(x.sources,y.sinks)|rectangle(t,s))


def admissible(x):
    """Largest nucleus subquantale containing all passing endomorphisms."""
    if x.source != x.target:
        raise ValueError("Expected endomorphism")
    if x.ordinary is None or not x.source.state.passes:
        return True
    s = x.ordinary.state
    V = x.source.frame.universe
    return s.passes or rectangle(V-s.sources,V-s.sinks)<=s.edges


def exclusion_witness(x):
    """A passing typed factor that exposes a missing complement edge."""
    if admissible(x):
        return None
    e,s = x.source.state,x.ordinary.state
    V = x.source.frame.universe
    u,v = min(rectangle(V-s.sources,V-s.sinks)-s.edges,key=repr)
    left,right = e.sinks|{v},e.sources|{u}
    edges = e.edges|rectangle(e.sources,left)|rectangle(right,e.sinks)
    y = ZeroArrow.lift(KaroubiArrow(x.source,x.source,State(left,right,edges,True)))
    if (u,v) not in nucleus_defect(x,y) or (u,v) not in nucleus_defect(y,x):
        raise AssertionError("Invalid exclusion witness")
    return y,(u,v)


def quotient_product(a,b):
    """Multiply closed representatives in the admissible nucleus image."""
    _parallel(a,b)
    if not (admissible(a) and admissible(b) and square(a)==a and square(b)==b):
        raise ValueError("Expected closed representatives in nucleus domain")
    return square(a.then(b))


def quotient_join(a,b):
    _parallel(a,b)
    if not (admissible(a) and admissible(b) and square(a)==a and square(b)==b):
        raise ValueError("Expected closed representatives in nucleus domain")
    return square(a.join(b))
