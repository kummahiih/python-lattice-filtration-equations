"""Contextual equality for the actual python-category-equations operations.

Ordinary vertices and the connector's literal I/O as C atoms are supported.
Other Category objects as opaque vertex labels are deliberately excluded:
an endpoint equal to I but not an Identity instance has different dispatch.
"""
from category_equations import Category, Identity, Zero


def context_key(term):
    """Graph equality plus the flags/dispatch used by upstream multiplication.

    A product can inherit the right term's operator and the left operation
    set's operator, even for an empty set. Compare connectors by identity
    throughout, including on edges whose callbacks may compare equal.
    Literal Identity and Zero also have special multiplication dispatch.
    """
    edges = frozenset((id(e.operator), e.source, e.sink) for e in term.operations)
    return (id(term.operator), id(term.operations.operator),
            frozenset(term.sinks), frozenset(term.sources), edges,
            term.is_identity(), term.is_zero(),
            type(term) if type(term) in (Identity, Zero) else None)


def context_equal(a, b):
    return context_key(a) == context_key(b) and a == b


def check_atom(atom, connector):
    if isinstance(atom, Category):
        if type(atom) not in (Identity, Zero) or atom.operator is not connector:
            raise ValueError("Category-valued atoms must be the same connector's literal I or O")
