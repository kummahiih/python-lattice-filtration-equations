"""Typed mathematical identities (not graph rewriting)."""
from .symbolic_maps import identity,linear_sum


def proposals(t):
    if t.op=="then":
        f,g=t.args
        if f.op=="id":
            yield "identity-left",g
        if g.op=="id":
            yield "identity-right",f
        if g.op=="inverse" and g.args[0]==f:
            yield "inverse-right",identity(f.source)
        if f.op=="inverse" and f.args[0]==g:
            yield "inverse-left",identity(f.source)
        if f.op=="then":
            a,b=f.args
            yield "associate-right",a.then(b.then(g))
        if g.op=="then":
            a,b=g.args
            yield "associate-left",f.then(a).then(b)
        if f.op=="sum":
            yield "distribute-left",linear_sum(*(a.then(g) for a in f.args))
        if g.op=="sum":
            yield "distribute-right",linear_sum(*(f.then(a) for a in g.args))
    elif t.op=="sum":
        a=t.args
        flat=tuple(x for v in a for x in (v.args if v.op=="sum" else (v,)))
        if flat!=a:
            yield "flatten-sum",linear_sum(*flat)
        if all(v.op=="then" for v in a):
            first,last=tuple(v.args[0] for v in a),tuple(v.args[1] for v in a)
            if all(x==first[0] for x in first):
                yield "factor-first",first[0].then(linear_sum(*last))
            if all(x==last[0] for x in last):
                yield "factor-last",linear_sum(*first).then(last[0])
    elif t.op=="dual":
        f=t.args[0]
        if f.op=="then":
            a,b=f.args
            yield "dual-composition",b.dual().then(a.dual())
        if f.op=="sum":
            yield "dual-sum",linear_sum(*(a.dual() for a in f.args))
        if f.op=="id":
            yield "dual-identity",identity(f.source.dual())
        if f.op=="inverse":
            yield "dual-inverse",f.args[0].dual().inverse()
    elif t.op=="inverse":
        f=t.args[0]
        if f.op=="inverse":
            yield "inverse-inverse",f.args[0]
        if f.op=="id":
            yield "inverse-identity",f
        if f.op=="then":
            a,b=f.args
            yield "inverse-composition",b.inverse().then(a.inverse())

# Double dual is not a literal typed equality: the current lattice object
# names distinguish L and Ldd. An explicit bidual isomorphism is needed.
