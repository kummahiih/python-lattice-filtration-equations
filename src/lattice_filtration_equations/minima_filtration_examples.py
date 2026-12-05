"""CIX: three small examples of length versus canonical degree filtrations."""
from .euclidean_minima import successive_minima
from .filtration import canonical_filtration
from .transformations import Lattice


EXAMPLES = (
    ("square", ((1, 0), (0, 1))),
    ("rectangle", ((1, 0), (0, 4))),
    ("tilted", ((6, 3), (3, 7))),
)


def compare(gram):
    """Return squared minima and the two chains of stage ranks.

    This example uses the existing exact solvers, not a new general solver.
    Equal length thresholds enter together.
    """
    certificate = successive_minima(Lattice("example", gram))
    if not certificate.verify():
        raise ArithmeticError("Minima certificate did not replay")
    minima = certificate.squared_minima
    length_ranks = (0,) + tuple(
        i for i in range(1, len(minima) + 1)
        if i == len(minima) or minima[i - 1] != minima[i]
    )
    degree_ranks = tuple(stage.rank for stage in canonical_filtration(gram))
    return minima, length_ranks, degree_ranks


def main():
    for name, gram in EXAMPLES:
        minima, length, degree = compare(gram)
        values = ", ".join(map(str, minima))
        chain = lambda ranks: " -> ".join(map(str, ranks))
        print(f"{name}: squared minima {values}")
        print(f"  length:    {chain(length)}")
        print(f"  canonical: {chain(degree)}")


if __name__ == "__main__":
    main()
