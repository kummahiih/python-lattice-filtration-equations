"""Bounded category formula synthesis on the observed finite frame.

Masks encode frozen edge membership of re-rooted stars only. They are
not contextual-equality keys for arbitrary category terms. Only + and -
are used inside the grammar; the caller restores both interfaces and
independently replays every completed step.
"""
from itertools import product

from category_equations import from_operator
from .graph_completion import _edges
from .compositional_deduction import expression_cost


# Two rounds of binary compositions, at most 64 retained masks. The
# budget is on semantic states, not all syntax trees or running time.
ROUNDS = 2
MAX_STATES = 64


def compact_stars(term,rows,columns,known,premise,active):
    """Return a possible cheaper formula for each active output.

    Target masks are obtained by decoding the arithmetic premise on
    observed inputs and named residuals, not by reading predicted edges.
    A mask is a local observation, not an unrestricted rewrite rule.
    """
    _,_,C = from_operator(term.operator)
    edges = _edges(term)
    inputs = tuple((u,c) for u,c in zip(rows,premise.coefficients) if c and u in known)
    weights = tuple(premise.coefficients[rows.index(u)] for u in active)
    full = (1<<len(columns))-1
    masks = tuple(sum(1<<j for j,v in enumerate(columns) if (u,v) in edges)
                  for u,_ in inputs)
    targets = [0]*len(active)
    patterns = tuple((bits,sum(w*b for w,b in zip(weights,bits)))
                     for bits in product((0,1),repeat=len(active)))
    # Decode the arithmetic once, before building any category formula.
    # This is synthesis work, separate from the independent decoder count.
    for j,res in enumerate(premise.residual):
        rhs = res-sum(c*((m>>j)&1) for (_,c),m in zip(inputs,masks))
        choices = [bits for bits,total in patterns if total==rhs]
        if len(choices)!=1:
            return None,0
        for i,bit in enumerate(choices[0]):
            if bit:
                targets[i] |= 1<<j

    def star(u,mask):
        return C(u)*C(*(v for j,v in enumerate(columns) if (mask>>j)&1))

    # First try exact named algebraic templates. A common nonzero factor
    # cancels in integer arithmetic; it is not category multiplication.
    explicit = None
    if len(active)==1:
        u,w = active[0],weights[0]
        if not any(premise.residual) and len(inputs)==2:
            coefficients = tuple(c for _,c in inputs)
            if set(coefficients)=={w,-w}:
                a,b = coefficients.index(-w),coefficients.index(w)
                explicit = ("signed-difference",star(u,masks[a])-star(u,masks[b]))
        if len(inputs)==1 and inputs[0][1]==w and all(r==w for r in premise.residual):
            explicit = ("complement",star(u,full)-star(u,masks[0]))
        if len(inputs)==1 and inputs[0][1]==-w and all(r in (-w,0,w) for r in premise.residual):
            plus = sum(1<<j for j,r in enumerate(premise.residual) if r==w)
            minus = sum(1<<j for j,r in enumerate(premise.residual) if r==-w)
            if plus or minus:
                x = star(u,masks[0])
                if plus:
                    x = x+star(u,plus)
                if minus:
                    x = x-star(u,minus)
                explicit = ("residual-update",x)

    # Each retained state is one cheapest representative under the
    # additive star tree cost. Interface costs are compared only by the
    # caller after append and repair. This is not a complete minimizer.
    pairs = 0
    out = []
    labels = []
    for u,target in zip(active,targets):
        best = {}

        def insert(mask,cost,make,label):
            if mask in best and best[mask][0]<=cost:
                return
            if mask not in best and len(best)>=MAX_STATES:
                return
            best[mask] = (cost,make(),label)

        if explicit is not None:
            label,x = explicit
            actual = _edges(x)
            if actual!=frozenset((u,v) for j,v in enumerate(columns) if (target>>j)&1):
                raise AssertionError("Signed template disagrees with arithmetic")
            insert(target,expression_cost(x),lambda:x,label)

        # Leaves are known incidence stars, the universe, empty star,
        # and named residual classes; never an arbitrary inferred mask.
        leaves = list(masks)+[full,0]
        if any(premise.residual):
            leaves += [sum(1<<j for j,r in enumerate(premise.residual) if r==v)
                       for v in sorted(set(premise.residual))]
        for mask in leaves:
            x = star(u,mask)
            insert(mask,expression_cost(x),lambda:x,"compact-formula")
        for _ in range(ROUNDS):
            snapshot = tuple(sorted(best.items()))
            for a,(ca,x,_) in snapshot:
                for b,(cb,y,_) in snapshot:
                    pairs += 1
                    cost = 1+ca+cb
                    insert(a|b,cost,lambda:x+y,"compact-formula")
                    insert(a & (full ^ b),cost,lambda:x-y,"compact-formula")
        if target not in best:
            return None,pairs
        _,x,label = best[target]
        out.append((u,x))
        labels.append(label)
    return (labels[0] if len(labels)==1 else "compact-formula",tuple(out)),pairs
