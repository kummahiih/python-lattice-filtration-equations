"""Exact supplied flags with A2 tensor quotients of rank two or four.

The rank-four semistability theorem is in doc/unequal-family-classification.md.
This module does not extend the unrestricted low-rank certifier or claim
to decide arbitrary rank-four metrics.
"""
from fractions import Fraction as F
from ._rational import native_fraction

from category_equations import from_operator
from sympy import ImmutableMatrix, symbols, expand, cancel

from .advanced_examples import projected_gram
from .coupled_examples import block_gram, FlagCertificate, QuotientCertificate
from .dual_examples import (
    _rational_matrix, determinant, inverse, rational_filtration, restricted_gram,
)
from .semantics import context_equal
from .unequal_classification import classify_unequal


def _positive(g):
    n = len(g)
    if (any(g[i][j] != g[j][i] for i in range(n) for j in range(n))
            or any(determinant(tuple(row[:i] for row in g[:i])) <= 0
                   for i in range(1, n+1))):
        raise ValueError("Expected a symmetric positive definite component Gram")


def certify_a2_flag(matrix, basis, ranks):
    """Certify a supplied component flag in K tensor H.

    Input basis consists of integral component rows; input ranks count
    components, not real lattice rank. Each increment is one or two.
    Output uses the existing FlagCertificate with actual lifted ranks.
    A noncanonical result is not a classification of the full lattice.
    """
    k = _rational_matrix(matrix)
    _positive(k)
    n = len(k)
    basis = tuple(tuple(row) for row in basis)
    ranks = tuple(ranks)
    if (len(basis) != n or any(len(row) != n for row in basis)
            or any(type(x) is not int for row in basis for x in row)
            or abs(determinant(basis)) != 1):
        raise ValueError("Expected a unimodular integral component basis")
    if (len(ranks) < 2 or ranks[0] != 0 or ranks[-1] != n
            or any(type(r) is not int for r in ranks)
            or any(b-a not in (1, 2) for a,b in zip(ranks, ranks[1:]))):
        raise ValueError("Expected a complete flag with one/two component blocks")

    g = block_gram(k)
    lifted = block_gram(basis, ((1,0),(0,1)))
    actual_ranks = tuple(2*r for r in ranks)
    adapted = restricted_gram(k, basis)
    full_adapted = restricted_gram(g, lifted)
    if full_adapted != block_gram(adapted) or abs(determinant(lifted)) != 1:
        raise AssertionError("Lifted basis identity failed")
    cumulative = tuple(determinant(restricted_gram(g, lifted[:r]))
                       for r in actual_ranks)
    quotients = []
    for i, (a,b) in enumerate(zip(ranks, ranks[1:])):
        width = b-a
        projected = projected_gram(adapted, a)
        q = tuple(row[:width] for row in projected[:width])
        full = projected_gram(full_adapted, 2*a)
        actual = tuple(row[:2*width] for row in full[:2*width])
        d = determinant(actual)
        if (actual != block_gram(q)
                or d != 3**width * determinant(q)**2
                or d != cumulative[i+1]/cumulative[i]):
            raise AssertionError("Projected tensor quotient identity failed")
        if width == 1:
            semistable = len(rational_filtration(actual)) == 2
        else:
            semistable = classify_unequal(q[0][0], q[0][1], q[1][1]).canonical_ranks == (0,4)
        quotients.append(QuotientCertificate(2*width, actual, d, semistable))
    return FlagCertificate(g, lifted, actual_ranks, tuple(quotients), cumulative)


def canonical_ranks(flag):
    """Merge consecutive tied semistable quotients; None if inconclusive.

    Applies the equal-slope extension theorem (examples IX) to certificates
    returned by certify_a2_flag. Decreasing slopes are never reordered.
    """
    if (type(flag) is not FlagCertificate or not flag.verify()
            or not all(q.semistable for q in flag.quotients)):
        return None
    comparisons = tuple(a.compare_slope(b)
                        for a,b in zip(flag.quotients, flag.quotients[1:]))
    if any(c > 0 for c in comparisons):
        return None
    return (0,) + tuple(r for r,c in zip(flag.ranks[1:-1], comparisons)
                        if c < 0) + (flag.ranks[-1],)


COLLECTIVE_BASIS = ((1,1,1),(0,1,0),(0,0,1))


def collective_tail(p, a, b, c, x, y):
    """Prescribe an A2 first block and a binary tensor tail in rank six.

    In the collective adapted basis, K has scalar block LDL form:
    [[p,px,py],[px,a+p*x*x,b+p*x*y],[py,b+p*x*y,c+p*y*y]].
    Exact rational input only. The tail is classified, not assumed stable.
    """
    if any(type(t) not in (int,F) for t in (p,a,b,c,x,y)):
        raise ValueError("Expected integer or Fraction parameters")
    p,a,b,c,x,y = map(native_fraction, (p,a,b,c,x,y))
    if not (p > 0 and a > 0 and a*c > b*b):
        raise ValueError("Require p>0, a>0 and a*c>b*b")
    adapted = ((p,p*x,p*y),
               (p*x,a+p*x*x,b+p*x*y),
               (p*y,b+p*x*y,c+p*y*y))
    k = restricted_gram(adapted, inverse(COLLECTIVE_BASIS))
    flag = certify_a2_flag(k, COLLECTIVE_BASIS, (0,1,3))
    if tuple(q.gram for q in flag.quotients) != (
            block_gram(((p,),)), block_gram(((a,b),(b,c)))):
        raise AssertionError("Collective Schur complement failed")
    return flag


def verify_universal_identities():
    """Exact symbolic cancellation and Schur identities on p != 0."""
    p,a,b,c,x,y = symbols("p a b c x y", real=True)
    t = ImmutableMatrix([[1,0,0],[x,1,0],[y,0,1]])
    d = ImmutableMatrix([[p,0,0],[0,a,b],[0,b,c]])
    adapted = t*d*t.T
    u = ImmutableMatrix(COLLECTIVE_BASIS)
    k = u.inv()*adapted*u.inv().T
    diagonal = sum(k[i,i] for i in range(3))
    cross = 2*sum(k[i,j] for i in range(3) for j in range(i+1,3))
    schur = adapted[1:,1:] - adapted[1:,:1]*adapted[:1,1:]/p
    return (expand(diagonal+cross-p) == 0
            and (schur-d[1:,1:]).applyfunc(cancel).is_zero_matrix is True
            and expand(k.det()-p*(a*c-b*b)) == 0)


def diagram(flag):
    """Select the collective rank-two stage, or merge at its slope wall."""
    if flag.ranks != (0,2,6):
        raise ValueError("Expected the rank-six two-block certificate")
    ranks = canonical_ranks(flag)
    if ranks is None:
        raise ValueError("No canonical diagram for an inconclusive flag")
    I,O,C = from_operator(lambda a,b: None)
    direct = C("Z")*C("L")
    mixed = C("Z")*C("W")*C("L")
    family = C("Z")*(C("W")+I)*C("L")
    target,excluded = (mixed,direct) if ranks == (0,2,6) else (direct,mixed)
    selected = family-excluded+C("Z")*O+O*C("L")
    if not context_equal(selected,target):
        raise AssertionError("Graph boundary repair failed")
    return selected,target


def main():
    from .discovery import discover_block_flag
    from .saturation import saturate
    assert verify_universal_identities()
    for p in (2,3,4):
        flag = collective_tail(p,F(13,4),F(5,4),F(13,4),1,-2)
        ranks = canonical_ranks(flag)
        print("p",p,"canonical ranks",ranks,
              "quotient squared covolumes",[q.det_squared for q in flag.quotients])
        if ranks is None:
            continue
        control = discover_block_flag(flag.gram,max_candidates=1000,max_support=3)
        print("bounded rank-two-only control",control.found,control.examined)
        expression,target = diagram(flag)
        for mode in ("plain","intersection","lattice"):
            result = saturate(expression,mode=mode,structural=True,
                              max_rounds=2,max_nodes=1000)
            assert result.verify() and context_equal(result.expression,target)
            print(mode,result.cost,result.expression)


if __name__ == "__main__":
    main()
