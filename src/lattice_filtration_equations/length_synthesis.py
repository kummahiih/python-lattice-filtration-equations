"""CIV: bounded synthesis of Euclidean length certificates.

Generate candidate evidence, then independently verify it using Chapters
XCVII--CIII. No arbitrary solver, quantum routine or cryptographic input.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations,islice
from math import gcd,lcm,comb
from .transformations import Lattice,identity_matrix
from .dual_examples import determinant,inverse
from .basis_construction import basis_from_full_rank
from .exterior_geometry import ExteriorPower
from .geometric_certificates import form_order,_power_product
from .factored_certificates import FactoredForm
from .derived_certificates import PolygonProof
from .euclidean_minima import distance_squared,_extend
from .filtration_length_bounds import certify_filtration_lengths,FiltrationLengthCertificate
from .lazy_lattice import LazyIncidenceLattice


def _budget(n,lo,hi,name):
    if type(n) is not int or not lo<=n<=hi:
        raise ValueError("Invalid "+name+" budget")


def _primitive(gram):
    """Integral positive form proportional to the metric, with content one."""
    den = lcm(*(x.denominator for row in gram for x in row))
    a = tuple(tuple(int(x*den) for x in row) for row in gram)
    g = gcd(*(x for row in a for x in row))
    return F(den,g),tuple(tuple(x//g for x in row) for row in a)


def _identity_candidate(gram,rounds,max_entries):
    """Find a certified lower enclosure of the smallest relative eigenvalue."""
    n = len(gram)
    I = identity_matrix(n)
    hi = min(gram[i][i] for i in range(n))
    if form_order(tuple(tuple(hi*v for v in row) for row in I),gram,max_entries=max_entries):
        return 1/hi,I
    dual = inverse(gram)
    lo = 1/sum(dual[i][i] for i in range(n))
    for _ in range(rounds):
        mid = (lo+hi)/2
        if form_order(tuple(tuple(mid*v for v in row) for row in I),gram,max_entries=max_entries):
            lo = mid
        else:
            hi = mid
    return 1/lo,I


def _factor_candidates(gram,rounds,max_entries):
    for method,(c,p) in (
            ("primitive",_primitive(gram)),
            ("identity",_identity_candidate(gram,rounds,max_entries))):
        yield method,c,p


def _family(lattice,suggestions):
    n = lattice.rank
    I = tuple(tuple(int(v) for v in row) for row in identity_matrix(n))
    vectors = set(I)
    for i,j in combinations(range(n),2):
        for sign in (-1,1):
            vectors.add(tuple(a+sign*b for a,b in zip(I[i],I[j])))
    extra = tuple(islice(suggestions,257))
    if len(extra)>256:
        raise ValueError("Too many suggested vectors")
    for x in extra:
        v = tuple(islice(x,n+1))
        if len(v)!=n or any(type(a) is not int for a in v) or not any(v):
            raise ValueError("Expected a nonzero native integer suggestion")
        if next(a for a in v if a)<0:
            v = tuple(-a for a in v)
        vectors.add(v)
    order = sorted(vectors,key=lambda x:(distance_squared(lattice,x,(0,)*n),x))
    echelon,out = [],[]
    for x in order:
        if _extend(echelon,x):
            out.append(x)
            if len(out)==n:
                return tuple(out)
    raise ArithmeticError("Coordinate units must span")


def _hull(gram,max_bits):
    n = len(gram)
    V = (F(1),)+tuple(determinant(tuple(row[:k] for row in gram[:k]))
                      for k in range(1,n+1))
    ranks = []
    for c in range(n+1):
        while len(ranks)>1:
            a,d = ranks[-2:]
            # Strict degree concavity: V_d^(c-a) < V_a^(c-d) V_c^(d-a).
            if _power_product(((V[d],c-a),(V[a],d-c),(V[c],a-d)),max_bits)<1:
                break
            ranks.pop()
        ranks.append(c)
    return tuple(ranks),V


def _slack(ranks,V,forms,rounds,max_bits):
    """Conservative rational upper enclosure of the required chord slack."""
    S = F(1)
    j = 0
    for f in forms:
        k,m,C = f.grade,f.exponent,f.bound
        while ranks[j+1]<k:
            j += 1
        a,b = ranks[j:j+2]
        A,D = V[a],V[b]
        p = _power_product(((C,b-a),(A,m*(b-k)),(D,m*(k-a))),max_bits)
        e = m*(b-a)
        if p<=1:
            continue
        lo,hi = F(1),p  # p>=p^(1/e), since p>1 and e>=1.
        for _ in range(rounds):
            mid = (lo+hi)/2
            if _power_product(((mid,e),(p,-1)),max_bits)>=1:
                hi = mid
            else:
                lo = mid
        S = max(S,hi)
    return S


@dataclass(frozen=True)
class LengthSynthesis:
    certificate: FiltrationLengthCertificate
    selected_methods: tuple  # explanatory selection log, not proof input

    def check(self,*,max_entries=4096,max_bits=1_000_000):
        if type(self.certificate) is not FiltrationLengthCertificate:
            raise TypeError("Expected raw filtration length evidence")
        return self.certificate.check(max_entries=max_entries,max_bits=max_bits)

    def verify(self,*,max_entries=4096,max_bits=1_000_000):
        return (type(self.certificate) is FiltrationLengthCertificate
                and self.certificate.verify(max_entries=max_entries,max_bits=max_bits))


def synthesize_lengths(lattice,*,suggestions=(),rounds=12,slack_rounds=16,
                       max_compound_rank=16,max_entries=4096,max_bits=1_000_000):
    """Construct a verified, possibly nonsharp length certificate.

    Rank 2--12, bounded pair/unit proposals and optional supplied vectors.
    Search only two elementary form families in an adapted chart, with
    a factored ambient fallback for large exterior powers.
    """
    if type(lattice) is not Lattice or not 2<=lattice.rank<=12:
        raise ValueError("Synthesis supports lattice rank 2 through 12")
    _budget(rounds,0,24,"form bisection")
    _budget(slack_rounds,0,24,"slack bisection")
    _budget(max_compound_rank,1,32,"compound rank")
    _budget(max_entries,1,4096,"entry")
    if type(max_bits) is not int or max_bits<1:
        raise ValueError("Expected positive bit budget")
    n = lattice.rank
    if n*n>max_entries:
        raise ValueError("Ambient form exceeds entry budget")
    family = _family(lattice,suggestions)
    basis = basis_from_full_rank(lattice,family)
    chart = basis.basis_change.source
    ranks,V = _hull(chart.gram,max_bits)
    ambient = tuple(_factor_candidates(chart.gram,rounds,max_entries))
    forms,checked,methods = [],[],[]
    for k in range(1,n):
        options = [("ambient-"+method,FactoredForm(chart,k,1,c,p,True))
                   for method,c,p in ambient]
        d = comb(n,k)
        if d<=max_compound_rank and d*d<=max_entries:
            K = ExteriorPower(chart,k).materialize(max_entries=max_entries).gram
            options.extend(("compound-"+method,FactoredForm(chart,k,1,c,p))
                           for method,c,p in _factor_candidates(K,rounds,max_entries))
        # Never choose a bound merely on an estimated eigenvalue.
        ranked = [(w.verify(max_entries=max_entries,max_bits=max_bits),method,w)
                  for method,w in options]
        v,method,w = min(ranked,key=lambda a:a[0].bound)
        forms.append(w)
        checked.append(v)
        methods.append((k,method))
    S = _slack(ranks,V,checked,slack_rounds,max_bits)
    proof = PolygonProof(chart,identity_matrix(n),ranks,tuple(forms),S).transport(basis.basis_change)
    certificate = certify_filtration_lengths(proof,family,max_entries=max_entries,max_bits=max_bits)
    return LengthSynthesis(certificate,tuple(methods))


def _incidence_lattice(metric):
    if type(metric) is not LazyIncidenceLattice or not 2<=metric.rank<=12:
        raise ValueError("Expected a lazy incidence metric of rank 2 through 12")
    return Lattice("incidence",tuple(tuple(metric.entry(a,b) for b in metric.rows)
                                     for a in metric.rows))


@dataclass(frozen=True)
class IncidenceLengthSynthesis:
    rows: tuple
    result: LengthSynthesis

    def verify(self,metric,*,max_entries=4096,max_bits=1_000_000):
        try:
            L = _incidence_lattice(metric)
            return (type(self.rows) is tuple and self.rows==metric.rows
                    and type(self.result) is LengthSynthesis and self.result.check(max_entries=max_entries,max_bits=max_bits).lattice==L)
        except (ValueError,TypeError,ArithmeticError,AttributeError):
            return False


def synthesize_incidence_lengths(metric,**kwargs):
    """Use the actual incidence Gram and optional signed-kernel suggestion.

    Symbolic destination cardinalities are never expanded. The final Gram
    and all certificate evidence are independently checked in rank budget.
    """
    L = _incidence_lattice(metric)
    suggestions = list(islice(kwargs.pop("suggestions",()),257))
    if len(suggestions)>256:
        raise ValueError("Too many suggested vectors")
    try:
        relation = metric.bipartite_relation()
    except ValueError:
        pass
    else:
        if not metric.cancels(relation):
            raise ArithmeticError("Incidence cancellation failed")
        if len(suggestions)==256:
            raise ValueError("No budget for incidence relation suggestion")
        suggestions.append(tuple(relation[k] for k in metric.rows))
    result = synthesize_lengths(L,suggestions=suggestions,**kwargs)
    return IncidenceLengthSynthesis(tuple(metric.rows),result)


def main():
    from category_equations import from_operator
    from .lazy_lattice import lazy_lattice
    _,_,C = from_operator(lambda a,b:None)
    metric = lazy_lattice(C("b")*C("X")+C("c")*C("Y"),
                          rows=("a","b","c"),cardinalities={"X":3,"Y":8})
    result = synthesize_incidence_lengths(metric)
    print("squared successive minima:",result.result.check().squared_minima)
    assert result.verify(metric)


if __name__=="__main__":
    main()
