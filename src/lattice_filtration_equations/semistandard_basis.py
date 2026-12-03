"""Fixed signed row-permutation examples for the (2,1) semistandard basis."""
from collections import Counter
from itertools import permutations

from category_equations import from_operator
from .semantics import context_equal


def row_basis_example(top, bottom):
    """The two displayed row entries and one fixed lower-left entry."""
    top = tuple(top)
    if (
        len(top) != 2
        or any(type(a) is not int or not 1 <= a <= 3 for a in (*top, bottom))
        or not (top[0] <= top[1] and top[0] < bottom)
    ):
        raise ValueError("Expected the fixed semistandard two-plus-one shape")
    distinct = tuple(dict.fromkeys(permutations(top)))
    _, O, C = from_operator(lambda left, right: None)
    all_labels = tuple(f"T:{j}" for j in range(len(distinct)))
    all_terms = O * (C("row") * C(*all_labels)) * O
    dropped = C()
    signed = {}
    for label, (left, right) in zip(all_labels, distinct):
        if left == bottom:
            dropped += O * (C("row") * C(label)) * O
            continue
        key = (right, tuple(sorted((left, bottom))))
        signed[label] = (key, 1 if left < bottom else -1)
    retained = all_terms - dropped
    source_rows = Counter()
    direct_rows = Counter()
    for edge in retained.operations:
        key, sign = signed[edge.sink]
        source_rows[key] += sign
    for key, sign in signed.values():
        direct_rows[key] += sign
    seen = tuple(sorted(signed))
    expected = O * (C("row") * C(*seen)) * O if seen else C()
    if not context_equal(retained, expected) or source_rows != direct_rows:
        raise ArithmeticError("The fixed row selector changed the signed sum")
    return dict(source_rows)


def exact_example():
    return row_basis_example((1, 2), 3), row_basis_example((1, 3), 2), row_basis_example((1, 1), 2)


def main():
    print(exact_example())


if __name__ == "__main__":
    main()
