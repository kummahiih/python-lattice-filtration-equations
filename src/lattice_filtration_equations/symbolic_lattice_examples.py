"""Executable LXXXI example without expanding any generator block."""
from category_equations import from_operator
from .symbolic_lattice import GeneratorGroup, SymbolicLattice


def example():
    _,_,C = from_operator(lambda a,b: None)
    a,b = GeneratorGroup("A",10**6),GeneratorGroup("B",10**6)
    L = SymbolicLattice(C(a)*C(b))
    assert L.rank == 2*10**6
    assert L.logical_features == 10**12
    assert L.quotient().rank == 1999999
    return L


if __name__ == "__main__":
    import tracemalloc
    tracemalloc.start()
    L = example()
    a,b = L.groups
    result = L.entry(a.at(0),b.at(0))
    determinant = L.bipartite_determinant()
    minima = L.shortest_squared(),L.quotient().shortest_squared()
    line_norm = L.norm_squared(L.signed_line())
    current,peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    print(L.rank,L.logical_features,L.storage_counts)
    print(determinant,minima,line_norm,result)
    print("traced Python bytes (current, peak):",current,peak)
    print("singleton pairing: at most 10 rational operations")
    print("category expression characters:",len("C(A)*C(B)"))
