"""Finite two-level ordered kernel control for the tensor-power proof."""


def lexicographic_composition(values):
    """Return decomposition and elementary rows in pair order.

    Each outer block has two scalar coordinates. Earlier elementary
    maps may add a later contribution, which must be killed by the
    ordered restriction. The decomposition rows are the coordinates.
    """
    a, b, c, d = values
    return (a, b, c, d), (a + b + c + d, b + d, c + d, d)


def agreement_on_ordered_term(values, index):
    projected, elementary = lexicographic_composition(values)
    if type(index) is not int or index not in range(len(projected)):
        raise ValueError("Expected a zero-based pair index")
    if any(projected[index + 1:]):
        raise ValueError("A later pair detects this vector")
    return projected[index] == elementary[index]


def main():
    print(lexicographic_composition((1, 0, 0, 5)))
    print(agreement_on_ordered_term((1, 2, 0, 0), 1))


if __name__ == "__main__":
    main()
