"""XXVI: typed residuals in the free-zero completion of XXV.

The cap is derived from the actual balanced product. No enumeration
of a hom-set is used by the residual solver. None in a state plan means
the distinct formal zero, not C() or literal O.
"""
from dataclasses import dataclass

from .categorical_foundations import State
from .categorical_completion import rectangle
from .hom_enrichment import PASS,bits,state,dependencies,ZeroArrow,join


@dataclass(frozen=True)
class ResidualPlan:
    """Replayable bit constraints for two ordinary typed operands."""
    allowed: frozenset
    constant_missing: frozenset
    blocked: frozenset
    greatest: State | None
    # Each clause (output bit, possible input bits) must be hit for equality.
    # None means equality is impossible even at the greatest factor.
    clauses: frozenset | None


def effects(d,fixed,*,unknown_right):
    """Constant output and independent contributions of admissible input bits."""
    s,t,e,p = fixed.sinks,fixed.sources,fixed.edges,fixed.passes
    z = frozenset()
    constant = bits(State(s,z,e)) if unknown_right else bits(State(z,t,e))
    contributions = {}
    for bit in d.forced|d.optional:
        kind = bit[0]
        if kind=="edge":
            out = {bit}
        elif kind=="left":
            x = bit[1]
            if unknown_right:
                out = {("edge",u,x) for u in t}
                if p:
                    out.add(bit)
            else:
                out = {bit}
        elif kind=="right":
            y = bit[1]
            if unknown_right:
                out = {bit}
            else:
                out = {("edge",y,v) for v in s}
                if p:
                    out.add(bit)
        elif bit==PASS:
            out = ({("right",u) for u in t} if unknown_right
                   else {("left",v) for v in s})
            if p:
                out.add(PASS)
        else:
            raise AssertionError("Unexpected bit")
        contributions[bit] = frozenset(out)
    return constant,contributions


def ordinary_plan(d,fixed,bound,*,unknown_right):
    """Pure state calculation; d and operands must have compatible types.

    The caller supplies dependencies of the unknown typed hom. In a valid
    typed problem the raw allowed bits already form an ideal whenever the
    constant is permitted, and all forced bits are allowed.
    """
    constant,contributions = effects(d,fixed,unknown_right=unknown_right)
    want = bits(bound)
    missing = constant-want
    blocked = frozenset((bit,out-want) for bit,out in contributions.items()
                        if not out<=want)
    allowed = frozenset(contributions)-frozenset(bit for bit,_ in blocked)
    if missing:
        return ResidualPlan(allowed,missing,blocked,None,None)
    if not d.forced<=allowed or not d.is_ideal(allowed-d.forced):
        raise AssertionError("Typed residual cap must contain forced bits and be an ideal")
    greatest = d.decode_state(allowed-d.forced)
    base = constant.union(*(contributions[k] for k in d.forced))
    clauses = frozenset((out,frozenset(k for k in allowed-d.forced
                                      if out in contributions[k]))
                        for out in want-base)
    if any(not ks for _,ks in clauses):
        clauses = None
    return ResidualPlan(allowed,missing,blocked,greatest,clauses)


@dataclass(frozen=True)
class Residual:
    factor: ZeroArrow
    composite: ZeroArrow
    bound: ZeroArrow
    plan: ResidualPlan | None

    @property
    def exact(self):
        return self.composite==self.bound


def _solve(fixed,bound,*,unknown_right):
    if unknown_right:
        if fixed.source!=bound.source:
            raise ValueError("Fixed left arrow and bound must have the same source")
        a,b = fixed.target,bound.target
    else:
        if fixed.target!=bound.target:
            raise ValueError("Fixed right arrow and bound must have the same target")
        a,b = bound.source,fixed.source
    d = dependencies(a,b)
    plan = None
    if fixed.ordinary is None:
        factor = ZeroArrow.lift(d.arrow(d.optional))
    elif bound.ordinary is None:
        factor = ZeroArrow(a,b)
    else:
        plan = ordinary_plan(d,fixed.ordinary.state,bound.ordinary.state,
                             unknown_right=unknown_right)
        factor = (ZeroArrow(a,b) if plan.greatest is None else
                  ZeroArrow.lift(d.arrow(plan.allowed-d.forced)))
    composite = fixed.then(factor) if unknown_right else factor.then(fixed)
    if not composite.leq(bound):
        raise AssertionError("Residual is not feasible in actual composition")
    if plan is not None and (plan.clauses is not None)!=(composite==bound):
        raise AssertionError("Exact-cover criterion differs from actual composition")
    return Residual(factor,composite,bound,plan)


def right_factor(fixed_left,bound):
    """Greatest x with fixed_left.then(x) <= bound; types are inferred."""
    return _solve(fixed_left,bound,unknown_right=True)


def left_factor(fixed_right,bound):
    """Greatest x with x.then(fixed_right) <= bound; types are inferred."""
    return _solve(fixed_right,bound,unknown_right=False)


def principal_terms(arrow):
    """Least arrow plus principal ideals at the maximal optional bits."""
    d = dependencies(arrow.source,arrow.target)
    ideal = d.ideal(arrow)
    maximal = ideal-{y for x,y in d.rules if x in ideal}
    return (d.arrow(frozenset()),)+tuple(d.arrow(d.principal(x)) for x in maximal)


def principal_composition(left,right):
    """Actual products of principal pieces, joined in the result hom.

    Not an optimization: includes the base/base and base/principal terms.
    """
    if left.target!=right.source:
        raise ValueError("Wrong compositional type")
    pieces = tuple(x.then(y) for x in principal_terms(left)
                   for y in principal_terms(right))
    result = pieces[0]
    for m in pieces[1:]:
        result = join(result,m)
    if result!=left.then(right):
        raise AssertionError("Principal composition failed")
    return result,pieces
