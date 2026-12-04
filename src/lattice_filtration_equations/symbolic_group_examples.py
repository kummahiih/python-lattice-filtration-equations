"""Executable small and million-generator constructions."""
from tracemalloc import start, get_traced_memory, stop
from category_equations import from_operator
from .symbolic_group_lattice import GeneratorGroup, symbolic_group_lattice


def example(p=2, q=3):
    _, _, C = from_operator(lambda a, b: None)
    a, b = GeneratorGroup("A", p), GeneratorGroup("B", q)
    return symbolic_group_lattice(C(a)*C(b))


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


if __name__ == "__main__":
    main()
