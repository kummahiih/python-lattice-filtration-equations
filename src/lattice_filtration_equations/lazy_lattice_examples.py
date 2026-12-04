"""LXXX: category equations as lazy lattice constructors."""
from fractions import Fraction
from category_equations import from_operator
from .lazy_lattice import lazy_lattice, lazy_pair_lattice


def example(m=3, *, regularizer=1, perturb=False):
    """Chapter XIII motif using four symbolic groups rather than 4m labels."""
    _, _, C = from_operator(lambda a, b: None)
    term = (C("a", "c")*C("X") + C("a", "d")*C("Y")
            + C("b", "c")*C("Z") + C("b", "d")*C("W"))
    sizes = dict.fromkeys("XYZW", m)
    if perturb:
        term = term + C("a")*C("U")
        sizes["U"] = 1
    return lazy_lattice(term, cardinalities=sizes, regularizer=regularizer)


def pair_example(m=3, *, regularizer=1):
    """An edge is a pair feature, not a generator-to-destination edge."""
    _, _, C = from_operator(lambda a, b: None)
    return lazy_pair_lattice(C("a", "b")*C("c", "d"),
                             cardinality=m, regularizer=regularizer)


def degree_law_example():
    """Metric part of XXXII's nonsaturated image example, Lemma 10.5."""
    _, _, C = from_operator(lambda a, b: None)
    lattice = lazy_lattice(C("a", "b")*C("shared") + C("a")*C("private"),
                           cardinalities={"shared": 2})
    line = {"a": 1, "b": -1}
    q = lattice.quotient(line)
    return lattice.norm_squared(line), q.entry("b", "b")


def main():
    lattice = example()
    v = lattice.bipartite_relation()
    q = lattice.quotient(v)
    print("Signed relation:", v)
    print("Line squared norm:", q.line_squared)
    print("Quotient norm and cross term:", q.entry("b", "b"), q.entry("c", "d"))
    assert q.line_squared == 4 and q.entry("b", "b") == Fraction(27, 4)
    assert q.entry("c", "d") == Fraction(-1, 4)
    huge = example(1_000_000)
    assert huge.logical_destinations == 4_000_000 and len(huge.groups) == 4
    print("Four symbolic groups, logical destinations:", huge.logical_destinations)
    print("Paper Lemma 10.5 kernel/quotient squared lengths:", degree_law_example())


if __name__ == "__main__":
    main()
