"""CLXXXVIII. Two least-prime supports, a Fourier lattice and nine errors.

Each sparse word maps a site to a root-of-unity exponent. Occupied sites
have equal magnitude within a word. Normalization is implicit.
"""
from collections import Counter
from itertools import product

from sympy import Matrix, Poly, Symbol, ZZ, cyclotomic_poly

ERRORS = tuple(product((-1, 0, 1), repeat=2))
_X = Symbol("x")


def _positive(n: int) -> None:
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive integer")


def supports() -> tuple[tuple[int, ...], ...]:
    """Take the first dividing prime in the ordered sieve on one cell."""
    first = [next((p for p in (2, 3, 5) if r % p == 0), None) for r in range(30)]
    return tuple(tuple(r for r, p in enumerate(first) if p == q) for q in (3, 5))


def _cyclotomic(n: int) -> Poly:
    return Poly(cyclotomic_poly(n, _X), _X, domain=ZZ)


def moment_matrix(cells: int) -> Matrix:
    """Integer constraints on a rational overlap vector at modes -2 through 2.

    Expand each evaluation in the power basis of the cyclotomic field.
    The complex-amplitude lower bound uses Fourier inversion in the chapter.
    """
    _positive(cells)
    phi = _cyclotomic(cells)
    roots = [Poly(_X**t, _X, domain=ZZ).rem(phi) for t in range(cells)]
    return Matrix([[roots[d*t % cells].nth(i) for t in range(cells)]
                   for d in range(-2, 3) for i in range(phi.degree())])


def sieve_words(cells: int, frequency: int = 3) -> tuple[dict[int, int], ...]:
    """Build both words in dimension 30*cells. Frequency zero removes the signs."""
    _positive(cells)
    if type(frequency) is not int:
        raise ValueError("Expected an integer frequency")
    return tuple({30*t + r: 30*(frequency*j*t % cells)
                  for t in range(cells) for r in residues}
                 for j, residues in enumerate(supports()))


def syndrome_table(cells: int) -> dict[tuple[int, int], tuple[int, int]]:
    """Return (Fourier bin, shifted residue) -> (shift, phase) on occupied slots."""
    _positive(cells)
    table = {}
    for j, residues in enumerate(supports()):
        for a, b in ERRORS:
            for r in residues:
                slot = ((3*j + b) % cells, r + a)
                if slot in table:
                    raise ValueError(f"Overlapping output at {slot}")
                table[slot] = (a, b)
    return table


def gram_failures(dimension: int, words: tuple[dict[int, int], ...]) -> tuple:
    """Return all ordered pairs failing the orthonormal error-image test.

    This stronger, nondegenerate test need not hold for every correctable code.
    Compute X^a Z^b in the original site basis, without the syndrome table.
    """
    _positive(dimension)
    if len(words) != 2 or any(not word for word in words):
        raise ValueError("Expected two nonempty words")
    phi = _cyclotomic(dimension)
    images = {}
    for j, word in enumerate(words):
        if any(type(x) is not int or not 0 <= x < dimension or type(e) is not int
               for x, e in word.items()):
            raise ValueError("Invalid site or exponent")
        for a, b in ERRORS:
            images[j, a, b] = {(x+a) % dimension: (e+b*x) % dimension
                               for x, e in word.items()}

    failures = []
    for left, u in images.items():
        for right, v in images.items():
            terms = Counter((v[x]-u[x]) % dimension for x in u.keys() & v.keys())
            if left == right:
                terms[0] -= len(words[left[0]])
            polynomial = Poly.from_dict(dict(terms), _X, domain=ZZ)
            if not polynomial.rem(phi).is_zero:
                failures.append((left, right))
    return tuple(failures)


def main() -> None:
    print("Sieve residues:", supports())
    print("Ranks for 1 to 6 cells:", [moment_matrix(n).rank() for n in range(1, 7)])
    vector, = moment_matrix(6).nullspace()
    vector = vector / vector[0]
    print("Primitive overlap:", tuple(vector), "squared length:", vector.dot(vector))
    print("Occupied decoder slots:", len(syndrome_table(6)))
    gkp = ({0: 0, 6: 0, 12: 0}, {3: 0, 9: 0, 15: 0})
    for name, n, words in (("Positive", 180, sieve_words(6, 0)),
                           ("Alternating", 180, sieve_words(6)),
                           ("Finite GKP", 18, gkp)):
        failures = gram_failures(n, words)
        print(f"{name} in dimension {n}: {len(failures)} of 324 entries disagree")


if __name__ == "__main__":
    main()
