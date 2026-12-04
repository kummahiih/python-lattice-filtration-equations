"""Geometric simplification, separate from ordinary category rewrites.

The normalizer retains the original connection semantics. Every accepted
rewrite preserves the actual category graph and literal I/O status.
"""
from category_equations import CategoryOperations
from .geometry import TransformedTerm, s, t, d, f, l, Vector, _normal, _map_vector
from .crystal import PeriodicCrystal


def _rebuild(term, left, right):
    op = term.processed_term.operation
    if op == CategoryOperations.ADD:
        return left + right
    if op == CategoryOperations.DISCARD:
        return left - right
    if op == CategoryOperations.ARROW:
        return left * right
    raise ValueError("unknown category operation")


def _apply(term, operand):
    if term.kind == "t":
        return t(operand, term.parameter, plane=term.plane)
    return {"s": s, "d": d, "f": f, "l": l}[term.kind](operand, term.parameter)


def _same(a, b):
    return (a == b and a.is_identity() == b.is_identity()
            and a.is_zero() == b.is_zero())


def remove_identity(term):
    if isinstance(term, TransformedTerm):
        if (term.kind == "t" and term.parameter == 0 or
                term.kind == "s" and term.parameter == 1 or
                term.kind == "d" and all(x == 0 for x in term.parameter)):
            return term.operand


def combine_nested(term):
    if not isinstance(term, TransformedTerm) or not isinstance(term.operand, TransformedTerm):
        return None
    inner = term.operand
    if term.kind == inner.kind == "s":
        return s(inner.operand, _normal(term.parameter*inner.parameter))
    if term.kind == inner.kind == "t" and term.plane == inner.plane:
        return t(inner.operand, _normal(inner.parameter+term.parameter), plane=term.plane)
    if term.kind == inner.kind == "d":
        return d(inner.operand, Vector(x+y for x, y in zip(inner.parameter, term.parameter)))
    if term.kind == inner.kind == "f" and term.parameter == inner.parameter:
        return inner.operand
    if term.kind == inner.kind == "l":
        return l(inner.operand, term.parameter)


def commute_scale(term):
    # Canonical order: scaling outside turning. Never reorder different planes.
    if (isinstance(term, TransformedTerm) and term.kind == "t" and
            isinstance(term.operand, TransformedTerm) and term.operand.kind == "s"):
        inner = term.operand
        return s(t(inner.operand, term.parameter, plane=term.plane), inner.parameter)


def factor_common(term):
    if isinstance(term, TransformedTerm) or term.processed_term is None:
        return None
    left, right = term.processed_term.sink, term.processed_term.source
    if not isinstance(left, TransformedTerm) or not isinstance(right, TransformedTerm):
        return None
    if (left.kind, left.parameter, left.plane) != (right.kind, right.parameter, right.plane):
        return None
    # Difference requires injectivity: zero scaling and overwriting labels may collapse endpoints.
    if term.processed_term.operation == CategoryOperations.DISCARD:
        if left.kind == "l" or (left.kind == "s" and left.parameter.is_zero is not False):
            return None
    return _apply(left, _rebuild(term, left.operand, right.operand))


def move_displacement(term):
    # Put the displacement outside linear maps, transforming its vector too.
    if (isinstance(term, TransformedTerm) and term.kind in ("t", "s", "f")
            and isinstance(term.operand, TransformedTerm) and term.operand.kind == "d"):
        inner = term.operand
        return d(_apply(term, inner.operand),
                 _map_vector(inner.parameter, term.kind, term.parameter, term.plane))


def move_label(term):
    # Labels commute with geometry, but not with other label overwrites.
    if (isinstance(term, TransformedTerm) and term.kind != "l"
            and isinstance(term.operand, TransformedTerm) and term.operand.kind == "l"):
        inner = term.operand
        return l(_apply(term, inner.operand), inner.parameter)


CRYSTAL_RULES = (move_displacement, move_label)
GEOMETRIC_RULES = (remove_identity, combine_nested, commute_scale,
                   *CRYSTAL_RULES, factor_common)


def simplify_geometry(term):
    """Bottom-up, deterministic simplification; no ordinary search is invoked."""
    if isinstance(term, PeriodicCrystal):
        return PeriodicCrystal(simplify_geometry(term.motif), term.periods)
    if isinstance(term, TransformedTerm):
        rebuilt = _apply(term, simplify_geometry(term.operand))
    elif term.processed_term is not None:
        rebuilt = _rebuild(term, simplify_geometry(term.processed_term.sink),
                           simplify_geometry(term.processed_term.source))
    else:
        return term
    if _same(term, rebuilt):
        term = rebuilt
    for rule in GEOMETRIC_RULES:
        candidate = rule(term)
        if candidate is not None and _same(term, candidate):
            return simplify_geometry(candidate)
    return term
