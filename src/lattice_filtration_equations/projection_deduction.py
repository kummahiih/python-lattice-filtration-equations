"""XXI: project exact certified local choices into pair-product bounds.

Projection is an outer approximation to the full Gram solution set:
each relation is enumerated on its own support, independently of other
relations. The local pattern cap never converts a skipped search into
an empty domain. No global realization is used for inference.
"""
from dataclasses import dataclass
from itertools import combinations, product

from category_equations import from_operator
from .graph_completion import _edges


@dataclass(frozen=True)
class LocalProjection:
    relation: int
    column: object
    support: tuple
    observed: tuple
    products: tuple
    choices: tuple | None   # None means skipped by the cap, not infeasible
    domain: tuple | None
    tests: int


@dataclass(frozen=True)
class ProjectionEvidence:
    pair: tuple
    target: int
    prior: tuple
    domains: tuple
    local: tuple

    @property
    def exclusions(self):
        return tuple(v for v,domain in self.domains if 1 not in domain)


def project_relation(obs,values,facts,pair,rel,index,v,max_patterns):
    support = tuple(u for u,w in zip(obs.rows,rel.coefficients) if w)
    weights = tuple(w for w in rel.coefficients if w)
    if not set(pair)<=set(support):
        return None
    known = tuple((u,values[u,v]) for u in support if (u,v) in values)
    active = tuple(u for u in support if (u,v) not in values)
    local = tuple((u,w,facts[u,w,v]) for u,w in combinations(support,2)
                  if (u,w,v) in facts)
    if 2**len(active)>max_patterns:
        return LocalProjection(index,v,support,known,local,None,None,0)
    choices = []
    for bits in product((0,1),repeat=len(active)):
        a = dict(known)
        a.update(zip(active,bits))
        if (sum(w*a[u] for u,w in zip(support,weights))==0
                and all(a[u]*a[w]==b for u,w,b in local)):
            choices.append(tuple(a[u] for u in support))
    i,j = (support.index(u) for u in pair)
    domain = tuple(sorted({x[i]*x[j] for x in choices}))
    return LocalProjection(index,v,support,known,local,tuple(choices),domain,2**len(active))


def projected_pair(obs,values,facts,pair,target,selected,max_patterns):
    """Intersect sound support projections, then saturate the sum bounds.

    Store complete local choice sets for every contributing relation,
    including explicit skipped records. Replaying the prefix recomputes
    them from the certified relation, known bits and prior product facts.
    """
    u,w = pair
    prior,domains,records,tests = [],[],[],0
    for v in obs.columns:
        aa = (values[u,v],) if (u,v) in values else (0,1)
        bb = (values[w,v],) if (w,v) in values else (0,1)
        possible = {a*b for a in aa for b in bb}
        if (u,w,v) in facts:
            possible.intersection_update((facts[u,w,v],))
        prior.append((v,tuple(sorted(possible))))
        for index,rel in enumerate(selected):
            p = project_relation(obs,values,facts,pair,rel,index,v,max_patterns)
            if p is None:
                continue
            records.append(p)
            tests += p.tests
            if p.domain is not None:
                possible.intersection_update(p.domain)
        domains.append((v,tuple(sorted(possible))))
    evidence = ProjectionEvidence(pair,target,tuple(prior),tuple(domains),tuple(records))
    if any(not domain for _,domain in domains):
        return None,(None,None),evidence,tests
    lo = sum(domain[0] for _,domain in domains)
    hi = sum(domain[-1] for _,domain in domains)
    if not lo<=target<=hi:
        return None,(lo,hi),evidence,tests
    forced,new = [],[]
    for (v,domain),(_,old) in zip(domains,prior):
        if len(domain)==1 or target==lo:
            bit = domain[0]
        elif target==hi:
            bit = domain[-1]
        else:
            continue
        if len(old)>1:
            new.append((u,w,v,bit))
        if bit:
            forced.extend((a,v,1) for a in pair if (a,v) not in values)
        else:
            if values.get((u,v))==1 and (w,v) not in values:
                forced.append((w,v,0))
            if values.get((w,v))==1 and (u,v) not in values:
                forced.append((u,v,0))
    return (tuple(forced),tuple(new)),(lo,hi),evidence,tests


def projected_stars(obs,values,pair,choice):
    """Re-root the certified possible-product classes, not output bits.

    Upper saturation uses the possible-one region; lower or interior
    uses the necessarily-one region. Remove the prior target domain.
    These named classes are computed before the bit consequences.
    """
    _,_,C = from_operator(obs.term.operator)
    evidence = choice.projection
    if evidence.pair!=pair:
        raise AssertionError("Wrong pair provenance")
    lo,hi = choice.bounds
    # At equal bounds, the two class definitions coincide.
    excluded = {v for v,domain in evidence.domains
                if (1 not in domain if evidence.target==hi else domain!=(1,))}
    stars,labels = [],[]
    for u in pair:
        expected = frozenset((a,v) for a,v,b in choice.forced if a==u and b)
        if not expected:
            continue
        universe = C(u)*C(*obs.columns)
        blocked = C(u)*C(*(v for v in obs.columns if v in excluded))
        known = C(u)*C(*(v for v in obs.columns if (u,v) in values))
        star = (universe-blocked)-known
        if _edges(star)!=expected:
            raise AssertionError("Projected category formula disagrees with certified bits")
        stars.append((u,star))
        labels.append("projected-region-difference")
    return tuple(stars),tuple(labels),len(stars)
