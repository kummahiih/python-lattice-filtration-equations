"""XXIV: the full Karoubi category, its nonpassing ideal and adjunctions.

All arrows are the previously checked actual contextual states.
Hom enumeration and cardinalities below use separate boundary
and edge choices, not a search over upstream expression trees.
"""
from itertools import product

from .categorical_foundations import State,subsets
from .categorical_completion import KaroubiObject,KaroubiArrow,rectangle


def canonical_nonpass(obj):
    return KaroubiObject(obj.frame,State(frozenset(),frozenset(),obj.state.edges))


def hom_regions(a,b):
    """Yield (flag,left,right,required edges), once per possible boundary.

    The remaining edges can be chosen arbitrarily in the fixed universe.
    """
    if a.frame is not b.frame:
        raise ValueError("Incompatible frames")
    s,t = a.state,b.state
    V = a.frame.universe
    for p in (False,True):
        if p and not (s.passes and t.passes):
            continue
        x = s.sinks|(t.sinks if p else frozenset())
        y = t.sources|(s.sources if p else frozenset())
        xs = (x,) if not s.passes else tuple(x|z for z in subsets(V-x))
        ys = (y,) if not t.passes else tuple(y|z for z in subsets(V-y))
        for X,Y in product(xs,ys):
            yield p,X,Y,s.edges|t.edges|rectangle(s.sources,X)|rectangle(Y,t.sinks)


def hom_states(a,b):
    """Finite exact hom description; exponential, intended as a control."""
    V = rectangle(a.frame.universe,a.frame.universe)
    for p,X,Y,H in hom_regions(a,b):
        for extra in subsets(V-H):
            yield State(X,Y,H|extra,p)


def hom_count(a,b):
    V = len(a.frame.universe)**2
    return sum(2**(V-len(H)) for _,_,_,H in hom_regions(a,b))


def nonpassing_factorization(arrow):
    """The ideal consists exactly of arrows factoring through a nonpass object."""
    s = arrow.state
    if s.passes:
        raise ValueError("A passing arrow cannot factor through a nonpassing object")
    middle = KaroubiObject(arrow.source.frame,State(frozenset(),frozenset(),s.edges))
    a = KaroubiArrow(arrow.source,middle,State(s.sinks,frozenset(),s.edges))
    b = KaroubiArrow(middle,arrow.target,State(frozenset(),s.sources,s.edges))
    if a.then(b)!=arrow:
        raise AssertionError("Nonpassing factorization failed")
    return a,b


def reflectable(obj):
    return not obj.state.passes or obj.state.sinks==obj.frame.universe


def coreflectable(obj):
    return not obj.state.passes or obj.state.sources==obj.frame.universe


def reflection_unit(obj):
    """Universal arrow to the nonpassing subcategory, iff it exists."""
    if not reflectable(obj):
        raise ValueError("No reflection: passing object lacks a full left boundary")
    return KaroubiArrow(obj,canonical_nonpass(obj),
                        State(obj.state.sinks,frozenset(),obj.state.edges))


def coreflection_counit(obj):
    if not coreflectable(obj):
        raise ValueError("No coreflection: passing object lacks a full right boundary")
    return KaroubiArrow(canonical_nonpass(obj),obj,
                        State(frozenset(),obj.state.sources,obj.state.edges))


def factor_reflection(arrow):
    if arrow.target.state.passes:
        raise ValueError("Expected a nonpassing target")
    eta = reflection_unit(arrow.source)
    result = KaroubiArrow(eta.target,arrow.target,
                         State(frozenset(),arrow.state.sources,arrow.state.edges))
    if eta.then(result)!=arrow:
        raise AssertionError("Reflection factorization failed")
    return result


def factor_coreflection(arrow):
    if arrow.source.state.passes:
        raise ValueError("Expected a nonpassing source")
    eps = coreflection_counit(arrow.target)
    result = KaroubiArrow(arrow.source,eps.source,
                         State(arrow.state.sinks,frozenset(),arrow.state.edges))
    if result.then(eps)!=arrow:
        raise AssertionError("Coreflection factorization failed")
    return result


def reflect_arrow(arrow):
    """Left adjoint on the maximal full subcategory of reflectable objects."""
    if not reflectable(arrow.source) or not reflectable(arrow.target):
        raise ValueError("Both endpoints must be reflectable")
    return factor_reflection(arrow.then(reflection_unit(arrow.target)))


def coreflect_arrow(arrow):
    """Right adjoint on the maximal full subcategory of coreflectable objects."""
    if not coreflectable(arrow.source) or not coreflectable(arrow.target):
        raise ValueError("Both endpoints must be coreflectable")
    return factor_coreflection(coreflection_counit(arrow.source).then(arrow))


def reverse_state(s):
    """Reverse frozen edges and exchange left/right boundaries."""
    return State(s.sources,s.sinks,frozenset((v,u) for u,v in s.edges),s.passes)


def reverse_object(obj):
    return KaroubiObject(obj.frame,reverse_state(obj.state))


def reverse_arrow(arrow):
    """Contravariant involution of the full Karoubi category."""
    return KaroubiArrow(reverse_object(arrow.target),reverse_object(arrow.source),
                        reverse_state(arrow.state))


def product_idempotent(a,b):
    """Exact criterion for the product of two idempotent objects."""
    if a.frame is not b.frame:
        raise ValueError("Incompatible frames")
    s,t = a.state,b.state
    X = s.sinks|(t.sinks if s.passes else frozenset())
    Y = t.sources|(s.sources if t.passes else frozenset())
    H = s.edges|t.edges|rectangle(s.sources,t.sinks)
    return rectangle(Y,X)<=H
