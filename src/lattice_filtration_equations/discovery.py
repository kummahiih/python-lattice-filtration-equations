"""Bounded discovery of canonical flags in coupled rank-two blocks.

The basis is generated, not supplied by the caller. The search uses
coordinate blocks and matching pair sums/differences, ranked by exact
projected covolume. All successful flags pass the independent verifier.
Failure to find a certificate is explicitly inconclusive.
"""
from dataclasses import dataclass
from itertools import combinations, product
from functools import reduce
from operator import mul, add

from category_equations import from_operator
from .coupled_examples import certify_flag, units, block_gram
from .dual_examples import _rational_matrix, determinant, rational_filtration, restricted_gram
from .advanced_examples import projected_gram
from .semantics import context_equal
from .saturation import saturate
from .egraph import expression_cost


@dataclass(frozen=True)
class SearchStep:
    # Block coefficients in the current remaining basis, not ambient labels.
    combination: tuple[int, ...]
    generators: tuple
    quotient_det_squared: object


@dataclass(frozen=True)
class DiscoveryResult:
    certificate: object
    steps: tuple[SearchStep, ...]
    examined: int
    stop_reason: str

    @property
    def found(self):
        return self.certificate is not None


def _moves(blocks, max_support=2):
    """Choose a signed combination of up to max_support matching blocks.

    The first nonzero coefficient is +1. Replacing that pivot block by
    the combination, then moving it to the front, is unimodular.
    """
    for i in range(len(blocks)):
        c = tuple(int(j == i) for j in range(len(blocks)))
        yield c, blocks[i], blocks[:i]+blocks[i+1:]
    for width in range(2,min(max_support,len(blocks))+1):
        for indices in combinations(range(len(blocks)),width):
            i = indices[0]
            for signs in product((-1,1),repeat=width-1):
                weights = dict(zip(indices,(1,)+signs))
                c = tuple(weights.get(j,0) for j in range(len(blocks)))
                b = tuple(tuple(sum(c[j]*blocks[j][k][l] for j in indices)
                                for l in range(len(blocks[i][k])))
                          for k in range(len(blocks[i])))
                yield c,b,blocks[:i]+blocks[i+1:]


def discover_block_flag(matrix,max_candidates=1000, *, max_support=2):
    """Search a bounded family of rank-two quotient flags.

    Input coordinates are grouped into consecutive pairs. max_support=2
    preserves the pairwise baseline; larger values allow collective moves.
    At each step
    project away from the accepted prefix and rank the proposed next
    blocks by squared covolume. Require exact rank-two semistability and
    a strict increase from the previous quotient. Backtrack if necessary.
    The budget counts candidate metric evaluations, not a time bound.
    A successful result is a canonical flag by the certificate theorem;
    a failure does not establish semistability or nonexistence of a flag.
    """
    if type(max_support) is not int or max_support < 1:
        raise ValueError("max_support must be a positive integer")
    if type(max_candidates) is not int or max_candidates < 0:
        raise ValueError("max_candidates must be a nonnegative integer")
    g = _rational_matrix(matrix)
    n = len(g)
    if n % 2:
        raise ValueError("Expected an even rank grouped into coordinate pairs")
    if any(g[i][j]!=g[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Gram must be symmetric")
    if any(determinant(tuple(row[:i] for row in g[:i]))<=0 for i in range(1,n+1)):
        raise ValueError("Gram must be positive definite")
    u = units(n)
    blocks = tuple(u[i:i+2] for i in range(0,n,2))
    examined = 0

    def search(prefix, remaining, previous, steps):
        nonlocal examined
        if not remaining:
            cert = certify_flag(g,prefix,tuple(range(0,n+1,2)))
            if not cert.canonical:
                raise AssertionError("Search produced an invalid certificate")
            return cert, steps
        candidates = []
        for combination,b,rest in _moves(remaining,max_support):
            if examined >= max_candidates:
                break
            examined += 1
            # Complete the trial basis with the unchanged blocks.
            basis = prefix + b + tuple(v for block in rest for v in block)
            p = projected_gram(restricted_gram(g,basis),len(prefix))
            q = tuple(row[:2] for row in p[:2])
            d = determinant(q)
            if previous is not None and d <= previous:
                continue
            if len(rational_filtration(q)) != 2:
                continue
            candidates.append((d,combination,b,rest))
        # Equal rank means comparing determinants is comparing slopes.
        # Stable ties prefer the simpler coordinate moves.
        candidates.sort(key=lambda c:(c[0],sum(abs(x) for x in c[1])))
        for d,c,b,rest in candidates:
            found = search(prefix+b,rest,d,steps+(SearchStep(c,b,d),))
            if found is not None:
                return found
        return None

    found = search((),blocks,None,())
    if found is None:
        return DiscoveryResult(None,(),examined,
                               "candidate_budget" if examined>=max_candidates else "no_certificate")
    return DiscoveryResult(found[0],found[1],examined,"certified")


def discovered_diagram(matrix,max_candidates=1000, *, max_support=2):
    """A discovered flag and its genuine category-equation inclusion chain.

    Stage labels refer to prefixes of the certificate's unimodular basis.
    This constructs the graph only after the geometric certificate passes.
    """
    result = discover_block_flag(matrix,max_candidates,max_support=max_support)
    if not result.found:
        return result,None
    _,_,C = from_operator(lambda a,b: None)
    return result,reduce(mul,(C("L"+str(r)) for r in result.certificate.ranks))


def main():
    for k in (((4,3),(3,4)),((4,-3),(-3,4)),((2,1,1),(1,5,2),(1,2,10)),
              ((4,0),(0,4))):
        result,chain = discovered_diagram(block_gram(k))
        print("K =",k,"status",result.stop_reason,"examined",result.examined)
        for step in result.steps:
            print("  block",step.combination,"generators",step.generators,
                  "quotient squared covolume",step.quotient_det_squared)
        if chain is not None:
            print("  canonical equation:",chain)
    from .coupled_examples import coupled_diagram
    from category_equations import EquationMap, simplify
    d=coupled_diagram()
    m=EquationMap(d.I,d.O,d.C,structural=True)
    found,path=simplify(d.selected,1,m)
    assert context_equal(found,d.canonical_chain)
    print("upstream structural rewrite:",found,"steps",len(path)-1)
    for name,t,human in (("candidate family",d.expanded,d.compact),
                         ("canonical selection",d.selected,d.canonical_chain)):
        print(name,"human cost",expression_cost(human))
        for mode in ("plain","intersection","lattice"):
            for structural in (False,True):
                r=saturate(t,mode=mode,max_rounds=3,max_nodes=1000,structural=structural)
                assert r.verify() and context_equal(r.expression,human)
                print(mode,"structural",structural,r.original_cost,"->",r.cost,
                      "nodes",r.created_enodes,"proposals",r.proposals,r.stop_reason,r.expression)


if __name__=="__main__":
    main()
