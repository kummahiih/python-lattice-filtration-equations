"""Executable small and million-generator constructions."""
from tracemalloc import start, get_traced_memory, stop
from category_equations import from_operator
from .symbolic_group_lattice import GeneratorGroup, symbolic_group_lattice


def example(p=2, q=3):
    _, _, C = from_operator(lambda a, b: None)
    a, b = GeneratorGroup("A", p), GeneratorGroup("B", q)
    return symbolic_group_lattice(C(a)*C(b))


def large_example(*, connected=True):
    """Four complete bipartite regions with a one-generator perturbation.

    The connected case adds weak bridges; the disconnected case adds
    a huge isolated group and a weakly frustrated triangle.
    """
    from fractions import Fraction as F
    _, _, C = from_operator(lambda a, b: None)
    groups = []
    left, right = [], []
    term = None
    for region in range(4):
        base = [GeneratorGroup(f"g{i:03}", 5_000_000+i)
                for i in range(50*region, 50*(region+1))]
        a, b = base[:25], base[25:]
        if region == 0:
            split = [GeneratorGroup("g000s", 1), GeneratorGroup("g000r", a[0].size-1)]
            a = split+a[1:]
        left.append(a)
        right.append(b)
        groups.extend(a+b)
        region_term = C(*a)*C(*b)
        term = region_term if term is None else term+region_term
    weights = {(left[0][0], right[0][0]): F(7,5)}
    if connected:
        for i in range(3):
            a, b = right[i][0], left[i+1][0]
            term += C(a)*C(b)
            weights[a,b] = F(1,10**15)
    else:
        a,b,d = (GeneratorGroup(s,100_000_000+i) for i,s in enumerate(("oddA","oddB","oddD")))
        term += C(a)*C(b)+C(b)*C(d)+C(d)*C(a)
        weights[d,a] = F(1,10**18)
        groups.extend((a,b,d,GeneratorGroup("isolated",100_000_000)))
    r, default = F(1,10**8), F(3,2)
    L = symbolic_group_lattice(term, groups=groups, weight=default, weights=weights, regularizer=r)
    # Description character counts, not optimal encodings or MDL measurements.
    metadata = ";".join(f"{g.name}:{g.size}" for g in sorted(groups))
    metadata += f";r={r};default={default};"
    metadata += ";".join(f"{a.name}>{b.name}:{w}" for (a,b),w in sorted(weights.items()))
    return L, len(str(term)), len(metadata)


def _witness_measurement(L, projected):
    from time import perf_counter
    start()
    t0 = perf_counter()
    w = L.shortest_witness(projected=projected)
    elapsed = perf_counter()-t0
    peak = get_traced_memory()[1]
    stop()
    metric = L.kernel_quotient() if projected else L
    assert metric.norm_squared(w.vector) == w.squared
    assert metric.is_primitive(w.vector)
    print("projected:", projected, "rank:", metric.rank, "squared:", w.squared,
          "method:", w.method, "seconds with tracing:", round(elapsed,6),
          "peak query Python bytes:", peak)
    print("witness constants/corrections:", len(w.vector.constants), len(w.vector.corrections),
          "norm numerator/denominator bits:", w.squared.numerator.bit_length(),
          w.squared.denominator.bit_length())
    print("cut vertices/edges/additions/comparisons/capacity bits/scale bits:",
          [(c.vertices,c.edges,c.additions,c.comparisons,c.capacity_bits,c.scale_bits)
           for c in w.cuts])
    print("signed nodes/pruned/settled edge terms:", w.search_nodes,
          w.search_pruned, w.search_edge_terms)


def benchmark():
    from fractions import Fraction as F
    from time import perf_counter
    for connected in (True, False):
        start()
        t0 = perf_counter()
        L, spelling, metadata = large_example(connected=connected)
        elapsed = perf_counter()-t0
        peak = get_traced_memory()[1]
        stop()
        Q = L.kernel_quotient()
        print("LXXXII connected:", connected, "rank:", L.rank,
              "pair features:", L.logical_features, "kernel rank:", Q.kernel_rank)
        print("descriptors:", L.storage_counts(), "equation/metadata characters:", spelling, metadata,
              "construction seconds with tracing:", round(elapsed,6),
              "peak construction Python bytes:", peak)
        for projected in (False, True):
            _witness_measurement(L, projected)
    _, _, C = from_operator(lambda a,b: None)
    for k in (6,10,14):
        groups = [GeneratorGroup(f"p{i:02}",10**6+i) for i in range(k)]
        term = C(groups[0])*C(groups[1])
        for i in range(1,k-1):
            term += C(groups[i])*C(groups[i+1])
        L = symbolic_group_lattice(term, regularizer=F(1,10**6),
            weights={(groups[k//2-1],groups[k//2]):F(1,10**12)})
        for projected in (False,True):
            t0 = perf_counter()
            w = L.shortest_witness(projected=projected)
            cut_time = perf_counter()-t0
            t0 = perf_counter()
            reference = L.shortest_squared_reference(projected=projected)
            reference_time = perf_counter()-t0
            assert reference == w.squared
            subsets = 2**k-1-int(projected)
            cut = w.cuts[0]
            print("overlap groups/projected/rank/features:", k, projected, L.rank, L.logical_features,
                  "cut seconds:", round(cut_time,6), "reference seconds:", round(reference_time,6),
                  "subsets/boundary tests:", subsets, subsets*(k-1),
                  "cut additions/comparisons:", cut.additions, cut.comparisons)


def main():
    start()
    L = example(10**6, 10**6)
    a, b = L.groups
    v = L.bipartite_relation()
    Q = L.quotient()
    D = L.determinant()
    value = L.entry(a.at(1), b.at(2))
    peak = get_traced_memory()[1]
    stop()
    print("rank, logical pair features:", L.rank, L.logical_features)
    print("retained descriptors:", L.storage_counts())
    print("signed constants, sparse corrections:", len(v.constants), len(v.corrections))
    print("determinant factors:", D.factors)
    print("sparse cross entry:", value)
    print("quotient rank, shortest squared norms:", Q.rank, L.shortest_squared(),
          Q.shortest_squared())
    print("pairing arithmetic operations (two distinct singleton supports):", 32)
    print("traced peak Python bytes (construction and queries, not RSS):", peak)
    print("construction spelling characters (excluding metadata):", len("C(A)*C(B)"))
    benchmark()


if __name__ == "__main__":
    main()
