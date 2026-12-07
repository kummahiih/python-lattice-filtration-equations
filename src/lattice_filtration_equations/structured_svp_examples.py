"""Worked exact SVP example for the word-derived min-Gram family.

Inspired by Ukkonen's online suffix-tree construction (1995), DOI
10.1007/BF01206331. We do not construct a suffix tree: the online
algorithm maintains scattered-subword degrees and a segment tree.
No new third-party dependencies are required.

Run python -m lattice_filtration_equations.structured_svp_examples.
"""
from .categorical_foundations import Frame
from .optional_factor_examples import gram, optional_product
from .online_word_lattice import OnlineWordLattice, reference_gram, shortest_dense


def worked_svp():
    """Solve the small word lattice abcab and verify a concrete witness."""
    word = "abcab"
    labels = tuple(dict.fromkeys(word))
    m = len(labels)
    frame = Frame(labels)
    term = optional_product(frame, word)
    edges = frame.state(term).edges
    adjacency = tuple(tuple(int((a, b) in edges) for b in labels)
                      for a in labels)
    degrees = tuple(map(sum, adjacency))
    # Rows of [I | M] are an explicit integral Euclidean lattice basis.
    basis = tuple(tuple(int(i == j) for j in range(m)) + row
                  for i, row in enumerate(adjacency))
    actual_gram = tuple(tuple(sum(a*b for a, b in zip(u, v))
                              for v in basis) for u in basis)
    category_gram = tuple(map(tuple, gram(frame, word)))
    reference, reference_diagonal = reference_gram(word)
    if actual_gram != category_gram or actual_gram != tuple(map(tuple, reference)):
        raise AssertionError("Category, incidence and Euclidean Grams disagree")

    online = OnlineWordLattice()
    prefixes = []
    for i, letter in enumerate(word, 1):
        determinant, minimum = online.append(letter)
        prefixes.append((word[:i], online.tridiagonal, determinant, minimum))
    h = online.tridiagonal
    if h != reference_diagonal:
        raise AssertionError("Online diagonal disagrees with reference")

    # The theorem says a minimum diagonal entry gives a shortest vector.
    # This illustrative O(m) scan extracts a coefficient witness, rather
    # than claiming constant-time recovery of a dense ambient vector.
    k = min(range(m), key=h.__getitem__)
    coefficients = tuple(int(i == k) - int(i == k+1) for i in range(m))
    vector = tuple(sum(c * row[j] for c, row in zip(coefficients, basis))
                   for j in range(2*m))
    squared_norm = sum(v*v for v in vector)
    if squared_norm != online.minimum_squared or squared_norm != shortest_dense(reference):
        raise AssertionError("Shortest-vector witness disagrees with dense control")

    return {
        "word": word, "labels": labels, "adjacency": adjacency,
        "degrees": degrees, "basis": basis, "gram": actual_gram,
        "diagonal": h, "determinant": online.determinant,
        "coefficients": coefficients, "shortest_vector": vector,
        "minimum_squared": squared_norm, "prefixes": tuple(prefixes),
    }


def main():
    result = worked_svp()
    for key, value in result.items():
        print(f"{key}: {value}")


if __name__ == "__main__":
    main()
