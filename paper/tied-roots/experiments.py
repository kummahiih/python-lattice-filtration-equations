"""Reproduce the exact tables and cross-checks. Python 3.10+ standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd, isqrt
from pathlib import Path
import sys
# Load the standard-library module directly for isolated pre-install replay.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src" / "lattice_filtration_equations"))
import tied_roots as t


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def direct(limit):
    """Independent graph enumeration. Each visit creates one edge (d,x)."""
    ends = [0]*(limit+1)
    for d in range(1, limit//2+1):
        for x in range(d+d, limit+1, d):
            ends[x] += 1
    for i in range(2, limit+1):
        ends[i] += ends[i-1]
    return ends


def oracle(E, n, q, upper):
    """No block/reduction/prefix assumptions. Enumerate every live cutoff."""
    check(upper < len(E))
    a, b = q.numerator, q.denominator
    return [x for x in range(n, upper+1) if x//n%2 == 0 and
            4*a*E[x] == b*(x//n)]


def check_all(E, n, q, upper):
    xs = oracle(E, n, q, upper)
    for mode in ("auto", "segment", "blocks"):
        check(t.recover(n, q, mode) == xs, n, q, mode, xs)
    w, target = t.params(n, q)
    for x in xs:
        k, r = divmod(x, w)
        check(0 <= r < n and k >= 1 and E[x] == target*k and t.accepts(n, q, x))
        check((E[w]+w-target)*k+r <= w)
    check(all(y-x >= w-n+1 >= n+1 for x, y in zip(xs, xs[1:])))
    return xs


TEN = [182575, 345587, 655875, 1102195, 1247801, 1392221, 1535597,
       1678041, 1819662, 2517608]
SIX = [650, 1178, 3067, 4381, 4809, 5233]


def certs(E):
    cases = [(3, 23, 3, [12]), (5, 46, 4, [12,20]), (5, 44, 4, []),
             (3, 36, 6, [38,42]), (5, 72, 8, [64,80]), (3, 16, 3, [6]),
             (3, 18, 3, [7]), (3, 24, 3, [8,13]), (237,7342,73,SIX),
             (5,174,119,[13951,13980]), (3,120,226,[51272,51290,51296]),
             (74047,4115036,1586,TEN)]
    for n,b,m,expected in cases:
        q = Q(1,b)
        w, target = t.params(n, q)
        upper = t.harmonic_cap(Q(b,4*n),m)
        xs = check_all(E,n,q,upper)
        check(xs == expected, n,b,xs)
        print("n b m U W T", n,b,m,upper,w,target,"hits",xs)
        if n in (237,74047):
            print("scale / first N at or above target, or right endpoint / signed E-target (prev if skipped)")
            for k in range(1,upper//w+1):
                lo, hi = k*w, min(k*w+n-1,upper)
                x = next((x for x in range(lo,hi+1) if E[x]>=target*k),hi)
                diff = E[x]-target*k
                print(k,x,diff, (E[x-1]-target*k if x>lo and diff>0 else '-'))
    for x,n in [(38,3),(42,3),(64,5),(80,5),(81,5)]:
        print("N bits n E row",x,format(x,'07b'),n,E[x],x//n)
    check(64^80 == 1<<4 and 80^81 == 1 and 72^73 == 1 and 16^18 == 2)
    check(t.tied(5,81)==Q(1,73))
    check(t.tied(9,24)==t.tied(11,24) and 9^11==2)
    check(t.correct(3,Q(1,36),40) is None)
    tests=0
    for n,b,top in [(3,36,60),(5,72,100),(237,7342,5600),(5,44,50)]:
        q=Q(1,b)
        w,_=t.params(n,q)
        xs=t.recover(n,q)
        for y in range(-10,top+1):
            close=[x for x in xs if abs(x-y)<=(w-n)//2]
            check(len(close)<=1 and t.correct(n,q,y)==next(iter(close),None))
            tests+=1
    print("local correction matched full lists",tests)


def grid(E):
    test = set()
    for n in range(3,152,2):
        for x in range(2*n,301):
            if x//n%2==0:
                test.add((n,Q(x//n,4*E[x])))
        if n<=31:
            for a in range(1,4):
                for b in range(1,22*n+1):
                    test.add((n,Q(a,b)))
    caps = {}
    hits = 0
    for n,q in sorted(test):
        z=1/(4*n*q)
        if z not in caps:
            caps[z]=t.harmonic_cap(z,50)
        hits+=bool(check_all(E,n,q,caps[z]))
    print("grid m=50: inputs, nonempty, empty, max cap",len(test),hits,len(test)-hits,max(caps.values()))
    for n,q,err in [(5,None,t.MissingReading),(4,Q(1,10),t.InadmissibleRow),
                    (3,0,ValueError),(3,0.2,ValueError),(3,-1,ValueError)]:
        try: t.recover(n,q)
        except err: pass
        else: raise AssertionError((n,q))
    for n,x in [(5,4),(5,9),(5,15)]:
        try: t.tied(n,x)
        except t.InadmissibleRow: pass
        else: raise AssertionError((n,x))
    print("8 invalid/missing or inadmissible cases rejected")
    # Round-to-nearest 1/100 with ties upward, cell displaying .06.
    rounded=list(t.interval(3,Q(11,200),Q(13,200)))
    check(rounded==[6,7], rounded)
    print("0.06 cell at n=3",rounded)


def query_tests(E):
    for n,b in [(5,46),(5,72),(5,174),(237,7342),(74047,4115036)]:
        xs=t.recover(n,Q(1,b))
        for ties_only in (True,False):
            a=list(t.queries(n,xs,ties_only))
            # Independent per-row oracle with both rational roots, no proxy keys.
            other=[]
            for j in range(3,min(xs)+1,2):
                if j==n: continue
                roots=[(Q((x//j+1)//2,2*E[x]),Q(x//j//2,2*E[x])) for x in xs]
                if ties_only and any(u!=v for u,v in roots): continue
                other.append((max(Counter(roots).values()),j))
            check(a==other)
            print("query",n,b,"ties" if ties_only else "live", "count",len(a),
                  "best (worst,j)",min(a,default=None),
                  "scores",dict(sorted(Counter(u for u,j in a).items())))
    for b in [46,72,174]:
        xs=t.recover(5,Q(1,b))
        for j in [3,7,11,13]:
            if j<=min(xs):
                print("5",b,j,[(str(u),str(v)) for u,v in (t.pair(j,x) for x in xs)])


def gamma(x):
    return 2*x.bit_length()-1


def errors(E):
    # All rules use the same domain filter, including after an error.
    S=[x for x in range(10,4096) if x//5%2==0]
    roots={x:Q(x//5,4*E[x]) for x in S}
    vals=sorted(set(roots.values()))
    ids={q:i for i,q in enumerate(vals)}
    print("domain, roots, E(4095), max a/b fields",len(S),len(vals),E[4095],
          max(q.numerator for q in vals),max(q.denominator for q in vals))
    check((len(vals)-1).bit_length()==11)
    check(max(q.numerator for q in vals)<512 and max(q.denominator for q in vals)<65536)
    print("lengths min, sum, max, mean, count below 12")
    for title, sizes in [
            ("bare a,b",[q.numerator.bit_length()+q.denominator.bit_length() for q in roots.values()]),
            ("gamma a,b",[gamma(q.numerator)+gamma(q.denominator) for q in roots.values()]),
            ("gamma N",[gamma(x) for x in S])]:
        print(title,min(sizes),sum(sizes),max(sizes),Q(sum(sizes),len(S)),sum(i<12 for i in sizes))
    print("root fiber sizes on S",sorted(Counter(Counter(roots.values()).values()).items()))
    print("floor divisions per E, total",sum(isqrt(x) for x in S))
    print("scheme, r, accepted shifts <=5, <=64, 1-bit N, distinct replacements, check-only, erased N, joint")
    valid=[0,0,0]
    for i in range(3):
        valid[i]=sum(y in roots for x in S for y in changes(x,i))
    print("destinations in S",valid)
    for name,r,f in [("raw",25,lambda x: roots[x].numerator*65536+roots[x].denominator),
                     ("ID",11,lambda x: ids[roots[x]]),
                     ("mod6",3,lambda x:x%6), ("mod7",3,lambda x:x%7),
                     ("mod2047",11,lambda x:x%2047),
                     ("mod33554431",25,lambda x:x%33554431),
                     ("copy",12,lambda x:x)]:
        tag={x:f(x) for x in S}
        freq=Counter(tag.values())
        accepted=[sum(tag.get(y)==tag[x] for x in S for y in changes(x,i)) for i in range(3)]
        pairs=sum(k*(k-1) for k in freq.values())
        check_only=erased=joint=0
        for x in S:
            for j in range(r):
                bad=tag[x]^(1<<j)
                check_only+=bad==tag[x]
                erased+=bad in freq
                joint+=sum(bad==tag.get(y) for y in changes(x,2))
        print(name,r,*accepted,pairs,check_only,erased,joint,
              "totals",len(S)*10,len(S)*128,len(S)*12,len(S)*(len(S)-1),len(S)*r,len(S)*r*12)
        if name=="raw":
            print("accepted flip pairs",[(x,y) for x in S for y in changes(x,2) if x<y and tag.get(y)==tag[x]])
            print("ambiguous groups",[(str(v),[x for x in S if roots[x]==v]) for v,k in Counter(roots.values()).items() if k>1])


def changes(x,i):
    if i==2:
        return (x^(1<<j) for j in range(12))
    r=(5,64)[i]
    return (x+d for d in range(-r,r+1) if d)


def fixed(E):
    for n in [3,5,11,237]:
        g=defaultdict(list)
        for x in range(2*n,100001):
            if x//n%2==0:
                h=x//n//2
                d=gcd(h,2*E[x])
                g[h//d,2*E[x]//d].append(x)
        hist=Counter(map(len,g.values()))
        print("fixed n <=100000 (local)",n,dict(sorted(hist.items())),
              "witness",max(g.values(),key=len))


if __name__=="__main__":
    E=direct(2519363)
    check(all(t.edges(x)==E[x] for x in range(10001)))
    print("hyperbola count matched independent edges for 0..10000")
    certs(E)
    grid(E)
    fixed(E)
    query_tests(E)
    errors(E)
    print("All checks passed.")
