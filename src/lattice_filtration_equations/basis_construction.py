"""LXXXIX: exact saturated prefix bases and Gram--Schmidt certificates.

Input vectors are coefficient rows in a named ambient Lattice; typed
basis changes have coefficient columns, as in transformations.py.
This is basis construction for a supplied full-rank set, not SVP.
"""
from dataclasses import dataclass
from fractions import Fraction as F

from .advanced_examples import matmul, transpose
from .dual_examples import determinant, inverse, restricted_gram
from .transformations import Lattice, LatticeMap, change_basis, exact_matrix


def _integer_rows(matrix, n):
    a = exact_matrix(matrix, n, n)
    if any(v.denominator != 1 for row in a for v in row):
        raise ValueError("Expected integral coefficient rows")
    return tuple(tuple(int(v) for v in row) for row in a)


def _schmidt(g):
    """LDL^T: g = mu * diag(squared lengths) * mu^T."""
    n = len(g)
    mu = [[F(i == j) for j in range(n)] for i in range(n)]
    lengths = []
    for i in range(n):
        for j in range(i):
            mu[i][j] = (g[i][j] - sum(mu[i][k] * mu[j][k] * lengths[k]
                                       for k in range(j))) / lengths[j]
        d = g[i][i] - sum(mu[i][k] ** 2 * lengths[k] for k in range(i))
        if d <= 0:
            raise ValueError("Gram must be positive definite")
        lengths.append(d)
    return mu, tuple(lengths)


def gram_schmidt_squared(gram):
    """Exact squared orthogonal lengths for a positive rational Gram."""
    return _schmidt(Lattice("Gram", gram).gram)[1]


def _flag_basis(vectors):
    """Integral column Euclid: V U = T lower triangular, U unimodular."""
    n = len(vectors)
    t = [list(row) for row in vectors]
    u = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            while t[i][j]:
                q = t[i][i] // t[i][j]
                for matrix in (t, u):
                    for row in matrix:
                        a, b = row[i], row[j]
                        row[i], row[j] = b, a - q * b
        if not t[i][i]:
            raise ValueError("Expected a full-rank set of coefficient rows")
        if t[i][i] < 0:
            for matrix in (t, u):
                for row in matrix:
                    row[i] = -row[i]
    return [list(row) for row in _integer_rows(inverse(u), n)]


def _size_reduce(gram, rows):
    """Subtract nearest integral multiples, keeping every prefix span."""
    mu, _ = _schmidt(restricted_gram(gram, rows))
    for i in range(len(rows)):
        for j in reversed(range(i)):
            q = round(mu[i][j])  # exact Fraction; ties to even
            if q:
                rows[i] = [a - q * b for a, b in zip(rows[i], rows[j])]
                for k in range(j + 1):
                    mu[i][k] -= q * mu[j][k]
    return tuple(tuple(row) for row in rows)


@dataclass(frozen=True)
class BasisCertificate:
    """V = T B, with B unimodular and T lower triangular, diagonal > 0."""
    vectors: tuple
    basis: tuple
    triangular: tuple
    basis_change: LatticeMap
    input_squared: tuple
    basis_squared: tuple

    @property
    def index(self):
        """Index of the input full-rank span in the ambient lattice."""
        return abs(determinant(self.triangular))

    def verify(self):
        try:
            mapping = self.basis_change
            if (type(mapping) is not LatticeMap or any(type(rows) is not tuple
                    or any(type(row) is not tuple or any(type(x) not in (int,F) for x in row)
                           for row in rows) for rows in (self.vectors,self.basis,self.triangular))
                    or any(type(v) is not tuple or any(type(x) not in (int,F) for x in v)
                           for v in (self.input_squared,self.basis_squared))):
                return False
            ambient = mapping.target
            n = ambient.rank
            v = _integer_rows(self.vectors, n)
            b = _integer_rows(self.basis, n)
            t = _integer_rows(self.triangular, n)
            if (not mapping.is_isometric_isomorphism or mapping.matrix != transpose(b)
                    or any(t[i][i] <= 0 for i in range(n))
                    or any(t[i][j] for i in range(n) for j in range(i + 1, n))
                    or matmul(t, b) != v):
                return False
            mu, out = _schmidt(mapping.source.gram)
            _, original = _schmidt(restricted_gram(ambient.gram, v))
            return (out == self.basis_squared and original == self.input_squared
                    and all(abs(mu[i][j]) <= F(1, 2)
                            for i in range(n) for j in range(i))
                    and all(original[i] == t[i][i] ** 2 * out[i]
                            for i in range(n)))
        except (ValueError, TypeError, AttributeError, IndexError, ZeroDivisionError):
            return False


def basis_from_full_rank(lattice, vectors, *, name=None):
    """Construct an ambient basis with saturated input prefixes.

    Supports arbitrary positive rank and exact integer/Fraction metrics.
    Rejects dependent or nonintegral input, and performs no vector search.
    """
    if not isinstance(lattice, Lattice):
        raise TypeError("Expected a Lattice")
    v = _integer_rows(vectors, lattice.rank)
    b = _size_reduce(lattice.gram, _flag_basis(v))
    t = _integer_rows(matmul(v, inverse(b)), lattice.rank)
    mapping = change_basis(lattice, transpose(b), name or lattice.name + "-basis")
    result = BasisCertificate(v, b, t, mapping,
                              gram_schmidt_squared(restricted_gram(lattice.gram, v)),
                              gram_schmidt_squared(mapping.source.gram))
    if not result.verify():
        raise ArithmeticError("Basis certificate failed")
    return result


def main():
    lattice = Lattice("square", ((1, 0), (0, 1)))
    result = basis_from_full_rank(lattice, ((2, 0), (3, 2)))
    print("input squared lengths:", result.input_squared)
    print("basis squared lengths:", result.basis_squared)
    print("index:", result.index, "verified:", result.verify())
    assert result.verify()


if __name__ == "__main__":
    main()
