"""Fixed symmetric and alternating blocks for Proposition 20.6."""
from dataclasses import dataclass
from fractions import Fraction as F

from category_equations import from_operator

from .semantics import context_equal
from .transformations import matmul, transpose


@dataclass(frozen=True)
class WeakWeylControl:
    component_scales_squared: tuple
    cross_blocks_zero: bool
    projectors_sum_to_identity: bool
    routing_prefix_correct: bool
    integral_on_first_term: bool
    integral_everywhere: bool
    wrong_same_support: bool
    wrong_cross_zero: bool


def exact_control():
    """The two exact blocks of the tensor square of the 2D standard module."""
    symmetric = ((1, 0, 0, 0), (0, F(1, 2), F(1, 2), 0), (0, 0, 0, 1))
    alternating = ((0, 1, -1, 0),)
    wrong = ((0, 1, 1, 0),)
    sym_gram = ((1, 0, 0), (0, 2, 0), (0, 0, 1))
    sym_adj = matmul(transpose(symmetric), sym_gram)
    alt_adj = transpose(alternating)
    sym_rr = matmul(symmetric, sym_adj)
    alt_rr = matmul(alternating, alt_adj)
    cross_one = matmul(symmetric, alt_adj)
    cross_two = matmul(alternating, sym_adj)
    if sym_rr != ((1, 0, 0), (0, 1, 0), (0, 0, 1)) or alt_rr != ((2,),):
        raise ArithmeticError("The fixed adjoints do not have their asserted scales")

    ps = matmul(sym_adj, symmetric)
    aa = matmul(alt_adj, alternating)
    orth_sum = tuple(tuple(a + F(b, 2) for a, b in zip(row_s, row_a))
                     for row_s, row_a in zip(ps, aa))
    identity = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    # The elementary natural map into the same ambient tensor for the first
    # shape is the identity; as a rational projection ps need not be integral.
    on_first = matmul(ps, sym_adj) == sym_adj

    _, O, C = from_operator(lambda left, right: None)
    all_components = O * (C("tensor") * C("sym", "alt")) * O
    later = O * (C("tensor") * C("alt")) * O
    earlier = O * (C("tensor") * C("sym")) * O
    routed_prefix = context_equal(all_components - later, earlier)

    return WeakWeylControl(
        (sym_rr[0][0], alt_rr[0][0]),
        all(x == 0 for block in (cross_one, cross_two) for row in block for x in row),
        orth_sum == identity,
        routed_prefix,
        on_first,
        all(F(x).denominator == 1 for row in ps for x in row),
        tuple(bool(x) for x in alternating[0]) == tuple(bool(x) for x in wrong[0]),
        all(x == 0 for row in matmul(symmetric, transpose(wrong)) for x in row),
    )


@dataclass(frozen=True)
class TableauOrderControl:
    semistandard: bool
    prefixes_from_zero: tuple
    final_shape: bool
    dominant_from_zero: bool
    dominant_from_one: bool
    reversed_prefix_below: bool


def tableau_order_control():
    """Fixed two-box row: semistandard but not dominant from zero."""
    right_to_left = (2, 1)
    reverse = tuple(reversed(right_to_left))

    def prefixes(order, start):
        current = list(start)
        sequence = [tuple(current)]
        for x in order:
            current[x - 1] += 1
            sequence.append(tuple(current))
        return tuple(sequence)

    def shape(weight):
        return weight[0] >= weight[1] >= 0

    actual = prefixes(right_to_left, (0, 0))
    other = prefixes(reverse, (0, 0))
    # With equal total weight, compare the first differing prefixes.
    same_final = actual[-1] == other[-1]
    prefix_below = actual[1][0] < other[1][0]
    return TableauOrderControl(right_to_left[1] <= right_to_left[0], actual,
                               shape(actual[-1]), all(map(shape, actual)),
                               all(map(shape, prefixes(right_to_left, (1, 0)))),
                               same_final and prefix_below)


def main():
    print(exact_control())
    print(tableau_order_control())


if __name__ == "__main__":
    main()
