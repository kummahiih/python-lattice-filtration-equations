"""Fixed column weights for Definition 20.1 and the dimension in Fact 20.2."""
from fractions import Fraction
from itertools import combinations
from math import prod

from category_equations import from_operator
from .semantics import context_equal


def _prefix(weight):
    return tuple(sum(weight[:i]) for i in range(1, len(weight) + 1))


def weight_with_occurrences(columns):
    """Count repeated entries as distinct slots in a fixed three-letter shape."""
    _, O, C = from_operator(lambda a, b: None)
    indices = ("i:1", "i:2", "i:3")
    occurrences = tuple((f"s:{j}:{k}", x)
                        for j, column in enumerate(columns)
                        for k, x in enumerate(column))
    names = tuple(name for name, _ in occurrences)

    def rect(src, dst):
        return O * (C(*src) * C(*dst)) * O

    total = rect(indices, names)
    omit, explicit = C(), C()
    for i, index in enumerate(indices, start=1):
        keep = tuple(name for name, x in occurrences if x == i)
        discard = tuple(name for name, x in occurrences if x != i)
        if keep:
            explicit += rect((index,), keep)
        if discard:
            omit += rect((index,), discard)
    selected = total - omit
    if not context_equal(selected, explicit):
        raise ArithmeticError("Occurrence slots changed their incidence")
    weight = tuple(sum(edge.source == index for edge in selected.operations)
                   for index in indices)
    direct = tuple(sum(x == i for column in columns for x in column) for i in range(1, 4))
    if weight != direct:
        raise ArithmeticError("The occurrence residual changed the weight")
    return weight


def _weyl_dimension(shape):
    return prod(Fraction(shape[a] - shape[b] + b - a, b - a)
                for a in range(len(shape)) for b in range(a + 1, len(shape)))


def exact_example():
    """Shape (2,1,0), right-to-left columns of sizes one and two."""
    shape = (2, 1, 0)
    alphabet = (1, 2, 3)
    tableaux = tuple((single, pair) for single in combinations(alphabet, 1)
                     for pair in combinations(alphabet, 2))
    weights = tuple(weight_with_occurrences(t) for t in tableaux)
    highest = tuple(t for t, w in zip(tableaux, weights) if w == shape)
    if any(any(a > b for a, b in zip(_prefix(w), _prefix(shape))) for w in weights):
        raise ArithmeticError("A column weight exceeded the highest weight")
    low = weight_with_occurrences(((3,), (1, 3)))
    return len(tableaux), _weyl_dimension(shape), highest, _prefix(low), _prefix(shape)


def place_transport_example():
    """Exact local linear maps, not integral lattice morphisms."""
    from .transformations import matmul, transpose

    def diag(values):
        return tuple(tuple(value if i == j else 0 for j in range(len(values)))
                     for i, value in enumerate(values))

    pairs = tuple(combinations(range(3), 2))
    tensor_slots = tuple((i, j) for i in range(3) for j in range(3))
    metric = (4, 9, 16)
    gam = tuple(Fraction(1, i) for i in (2, 3, 4))
    t0 = diag((1,) * len(tensor_slots))
    th = diag(tuple(metric[i] * metric[j] for i, j in tensor_slots))
    w0 = diag((1,) * len(pairs))
    wh = diag(tuple(metric[i] * metric[j] for i, j in pairs))
    gt = diag(tuple(gam[i] * gam[j] for i, j in tensor_slots))
    gw = diag(tuple(gam[i] * gam[j] for i, j in pairs))
    wedge = tuple(tuple(int((i, j) == (a, b)) - int((j, i) == (a, b))
                        for i, j in tensor_slots) for a, b in pairs)

    def pullback(gamma, gram):
        return matmul(transpose(gamma), matmul(gram, gamma))

    # Same nonzero slots, but leave the e1 wedge e2 norm uncorrected.
    wrong = diag((Fraction(1, 3), Fraction(1, 8), Fraction(1, 12)))
    return (pullback(gt, th) == t0, pullback(gw, wh) == w0,
            matmul(wedge, gt) == matmul(gw, wedge),
            pullback(wrong, wh) == w0,
            matmul(wedge, gt) == matmul(wrong, wedge))


def main():
    print("Weights and dimensions:", exact_example())
    print("Local metric transport:", place_transport_example())


if __name__ == "__main__":
    main()
