"""Collective signed relations and unpaired rank-one/two flag discovery.

The candidate generators are deliberately bounded; their outputs are
not claimed exhaustive. Only an independently certified flag is returned.
The geometry of linear combinations is distinct from graph union.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from ._rational import native_fraction
from functools import cmp_to_key, reduce
from itertools import combinations
from operator import mul, add

from category_equations import from_operator, Equal
from .advanced_examples import projected_gram
from .coupled_examples import certify_flag, block_gram, units, reverse_dual_flag
from .discovery import _moves, discover_block_flag
from .dual_examples import _rational_matrix, determinant, rational_filtration, restricted_gram
from .semantics import context_equal
from .saturation import saturate
from .egraph import expression_cost


@dataclass(frozen=True)
class RelationMetric:
    coefficients: tuple
    generators: tuple
    diagonal: tuple
    cross: tuple
    gram: tuple


def relation_metric(matrix, coefficients, *, block_size=1):
    """Expand the metric of a signed combination into diagonal/cross terms.

    For matching generators, G(c) = sum_i c_i^2 G_ii +
    sum_{i<j} c_i c_j (G_ij + G_ji). The direct basis restriction is
    checked independently. This is a linear-algebra identity, not a law
    equating graph + with addition of lattice vectors.
    """
    g = _rational_matrix(matrix)
    c = tuple(coefficients)
    n = len(g)
    if (type(block_size) is not int or block_size < 1 or n%block_size
            or len(c)*block_size != n
            or any(type(x) is not int for x in c) or not any(c)):
        raise ValueError("Invalid integral block relation")
    if any(g[i][j]!=g[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Gram must be symmetric")
    b = block_size
    def block(i,j):
        return tuple(tuple(g[i*b+k][j*b+l] for l in range(b)) for k in range(b))
    def matrix_sum(terms):
        return tuple(tuple(sum((t[k][l] for t in terms),F(0))
                           for l in range(b)) for k in range(b))
    def scale(a,s):
        return tuple(tuple(s*x for x in row) for row in a)
    diagonal = matrix_sum([scale(block(i,i),x*x) for i,x in enumerate(c)])
    cross = matrix_sum([scale(matrix_sum([block(i,j),block(j,i)]),c[i]*c[j])
                        for i,j in combinations(range(len(c)),2)])
    gram = matrix_sum([diagonal,cross])
    generators = tuple(tuple(c[j//b] if j%b==k else 0 for j in range(n))
                       for k in range(b))
    if gram != restricted_gram(g,generators):
        raise AssertionError("Expanded and directly restricted Gram disagree")
    return RelationMetric(c,generators,diagonal,cross,gram)


@dataclass(frozen=True)
class UnpairedStep:
    # Rows in the current quotient basis, followed by ambient lifts.
    coefficients: tuple
    generators: tuple
    quotient_det_squared: F


@dataclass(frozen=True)
class UnpairedResult:
    certificate: object
    steps: tuple[UnpairedStep, ...]
    examined: int
    stop_reason: str

    @property
    def found(self):
        return self.certificate is not None


def _local_moves(basis, max_support):
    # Reuse the signed elementary move generator on singleton blocks.
    for _, chosen, rest in _moves(tuple((v,) for v in basis),max_support):
        yield chosen[0],tuple(v[0] for v in rest)


def _proposals(n,max_support,widths):
    """Each candidate prefix extends to a unimodular local basis."""
    for first,rest in _local_moves(units(n),max_support):
        if 1 in widths:
            yield (first,),rest
        if n>1 and 2 in widths:
            for second,tail in _local_moves(rest,max_support):
                yield (first,second),tail


def _span_key(rows):
    """Exact reduced row-echelon key for rational spans.

    All candidates are saturated, so equal rational spans give equal
    integral sublattices. The first complement is retained; different
    complements might enable different subsequent bounded moves.
    """
    rows = [list(map(native_fraction,row)) for row in rows]
    i = 0
    for j in range(len(rows[0])):
        pivot = next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if pivot is None:
            continue
        rows[i],rows[pivot] = rows[pivot],rows[i]
        p = rows[i][j]
        rows[i] = [x/p for x in rows[i]]
        for k in range(len(rows)):
            if k!=i:
                f=rows[k][j]
                rows[k]=[x-f*y for x,y in zip(rows[k],rows[i])]
        i+=1
        if i==len(rows):
            break
    return tuple(tuple(row) for row in rows)


def _slope_compare(a,b):
    # tuples (determinant, local generators, complement)
    da,ua,_=a
    db,ub,_=b
    x,y=da**len(ub),db**len(ua)
    if x!=y:
        return (x>y)-(x<y)
    # Favor a larger semistable block at equal slope.
    if len(ua)!=len(ub):
        return len(ub)-len(ua)
    return 0


def discover_unpaired_flag(matrix, max_candidates=10000, *, max_support=3,
                           widths=(1,2)):
    """Discover a certified flag without a prescribed pairing of coordinates.

    At each stage use signed elementary combinations of individual
    coordinates (up to max_support nonzero entries). Rank-two candidates
    use two successive unimodular replacements, not a fixed matching
    of coordinates. Deduplicate their spans within the current quotient,
    evaluate projected Gram matrices once per distinct span, and search
    by exact slope, retaining only semistable candidates. Backtrack on
    unsuccessful continuations. All final prefixes are independently
    checked by certify_flag. Only quotient ranks one and two are supported.

    max_candidates bounds metric evaluations, not generator enumeration
    or final certification time. Failure is inconclusive.
    """
    if type(max_support) is not int or max_support<1:
        raise ValueError("max_support must be a positive integer")
    if type(max_candidates) is not int or max_candidates<0:
        raise ValueError("max_candidates must be a nonnegative integer")
    widths=tuple(widths)
    if not widths or any(type(w) is not int or w not in (1,2) for w in widths):
        raise ValueError("Expected quotient widths one and/or two")
    g=_rational_matrix(matrix)
    n=len(g)
    if any(g[i][j]!=g[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Gram must be symmetric")
    if any(determinant(tuple(row[:i] for row in g[:i]))<=0 for i in range(1,n+1)):
        raise ValueError("Gram must be positive definite")
    examined=0

    def lift(rows,remaining):
        return tuple(tuple(sum(c*v[j] for c,v in zip(row,remaining))
                           for j in range(n)) for row in rows)

    def search(prefix,remaining,previous,steps):
        nonlocal examined
        if not remaining:
            ranks=(0,)+tuple(sum(len(s.generators) for s in steps[:i+1])
                              for i in range(len(steps)))
            cert=certify_flag(g,prefix,ranks)
            if not cert.canonical:
                raise AssertionError("Unpaired search produced invalid flag")
            return cert,steps
        if examined>=max_candidates:
            return None
        q=projected_gram(restricted_gram(g,prefix+remaining),len(prefix))
        seen=set()
        candidates=[]
        for rows,tail in _proposals(len(remaining),max_support,widths):
            if examined>=max_candidates:
                break
            key=_span_key(rows)
            if key in seen:
                continue
            seen.add(key)
            examined+=1
            h=restricted_gram(q,rows)
            d=determinant(h)
            if previous is not None:
                pd,pr=previous
                if pd**len(rows)>=d**pr:
                    continue
            if len(rational_filtration(h))!=2:
                continue
            candidates.append((d,rows,tail))
        candidates.sort(key=cmp_to_key(_slope_compare))
        for d,rows,tail in candidates:
            generators=lift(rows,remaining)
            found=search(prefix+generators,lift(tail,remaining),(d,len(rows)),
                         steps+(UnpairedStep(rows,generators,d),))
            if found is not None:
                return found
        return None

    found=search((),units(n),None,())
    if found is None:
        return UnpairedResult(None,(),examined,
                              "candidate_budget" if examined>=max_candidates else "no_certificate")
    return UnpairedResult(found[0],found[1],examined,"certified")


# In the adapted basis (e1+e2+e3,e2,e3), the first Gram is
# [[1,1,0],[1,5,1],[0,1,10]], with projected scalar pivots 1,4,39/4.
COLLECTIVE_K=((16,-5,-11),(-5,5,1),(-11,1,10))
# In that same adapted basis, the second is
# [[1,1,0],[1,5,2],[0,2,4]]. Its last projected block is 2*A2.
UNPAIRED_G=((12,-6,-6),(-6,5,2),(-6,2,4))


def collective_example():
    g=block_gram(COLLECTIVE_K)
    pairwise=discover_block_flag(g,max_support=2)
    collective=discover_block_flag(g,max_support=3)
    return pairwise,collective,relation_metric(g,(1,1,1),block_size=2)


@dataclass
class CandidateSelection:
    """A reusable inclusion-diagram identity with explicit boundary repair."""
    I: object
    O: object
    C: object
    candidates: tuple
    accepted: tuple
    expanded: object
    family: object
    selection: object
    target: object

    def verify(self):
        return (context_equal(self.expanded,self.family)
                and context_equal(self.selection,self.target)
                and self.target.sinks==self.family.sinks
                and self.target.sources==self.family.sources)


def select_branches(candidates,accepted, *, start="Z", end="L"):
    """Build a family with an optional direct edge and select nonempty branches.

    Labels denote distinct proper intermediate sublattices of a fixed
    ambient lattice. The caller must validate that interpretation.
    The graph identity removes rejected paths and the bypass, then
    restores the interfaces; it does not assert lattice-vector addition.
    """
    candidates,accepted=tuple(candidates),tuple(accepted)
    if (not accepted or len(set(candidates))!=len(candidates)
            or len(set(accepted))!=len(accepted)
            or not set(accepted)<=set(candidates)
            or start==end or {start,end}&set(candidates)):
        raise ValueError("Expected distinct intermediate labels and nonempty accepted subset")
    I,O,C=from_operator(lambda a,b:None)
    expanded=reduce(add,[C(start)*C(x)*C(end) for x in candidates]+[C(start)*C(end)])
    family=C(start)*(C(*candidates)+I)*C(end)
    rejected=tuple(x for x in candidates if x not in accepted)
    excluded=C(start)*(C(*rejected)+I)*C(end) if rejected else C(start)*C(end)
    selection=family-excluded+C(start)*O+O*C(end)
    target=C(start)*C(*accepted)*C(end)
    result=CandidateSelection(I,O,C,candidates,accepted,expanded,family,selection,target)
    if not result.verify():
        raise AssertionError("Candidate selection identity failed")
    return result


def collective_selection():
    """Each label denotes a saturated rank-two mixed sublattice.

    Every coefficient vector has a +1 pivot, so each generated block
    extends to a unimodular full basis. All are strict intermediates.
    The certified first stage determines which one is retained.
    """
    _,result,_=collective_example()
    if not result.found:
        raise AssertionError("Expected a certified collective flag")
    candidates={}
    for c,b,_ in _moves(tuple(units(6)[i:i+2] for i in range(0,6,2)),3):
        label="W"+''.join({-1:"-",0:"0",1:"+"}[x] for x in c)
        candidates[label]=(c,b)
    accepted=tuple(label for label,(c,b) in candidates.items()
                   if b==result.steps[0].generators)
    return candidates,select_branches(tuple(candidates),accepted)


def main():
    pairwise,result,m=collective_example()
    print("Pairwise:",pairwise.stop_reason,pairwise.examined)
    print("Collective:",result.stop_reason,result.examined)
    print("Relation:",m.coefficients,"diagonal",m.diagonal,"cross",m.cross,"Gram",m.gram)
    print("Ranks:",result.certificate.ranks,"quotients",
          [str(q.det_squared) for q in result.certificate.quotients])
    print("Dual certified:",reverse_dual_flag(result.certificate).canonical)
    for support in (2,3):
        r=discover_unpaired_flag(UNPAIRED_G,max_support=support)
        print("Unpaired support",support,r.stop_reason,r.examined)
        if r.found:
            print("  ranks",r.certificate.ranks,"basis",r.certificate.basis)
            print("  quotients",[str(q.det_squared) for q in r.certificate.quotients])
    candidates,s=collective_selection()
    print("Candidate family:",len(candidates),"selected:",s.accepted)
    print("Selected equation:",s.target)
    print("Upstream reconstruction:",Equal.factor_diagram(s.selection,s.I,s.O,s.C))
    for mode in ("plain","intersection","lattice"):
        for structural in (False,True):
            r=saturate(s.selection,mode=mode,max_rounds=2,max_nodes=1000,structural=structural)
            assert r.verify() and context_equal(r.expression,s.target)
            print(mode,"structural",structural,r.original_cost,"->",r.cost,
                  "nodes",r.created_enodes,r.stop_reason)


if __name__=="__main__":
    main()
