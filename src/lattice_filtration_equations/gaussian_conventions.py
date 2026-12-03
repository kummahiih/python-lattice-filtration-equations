"""LIII draft: exact covariance/form transport and Gaussian mass comparisons."""

from fractions import Fraction as F

from .gaussian_mass import mass_interval
from .lattice_conventions import off_diagonal
from .transformations import Lattice, identity_matrix, matmul, transpose


def covariance_witness():
    """Transport a scaled exponent form to the complementary dual basis."""
    lattice = Lattice("X", ((2, 1), (1, 2)))
    G, Gi = lattice.gram, lattice.dual().gram
    D = Lattice("scaled dual exponent form", ((1, 0), (0, 2)))
    # Suppress the common positive scalar alpha in the exponent form:
    # this matrix is alpha*Sigma in primal coefficient coordinates.
    sigma_bar = matmul(Gi, D.dual().gram)
    sigma_bar_inverse = matmul(D.gram, G)
    exponent_primal = matmul(G, sigma_bar_inverse)
    if matmul(sigma_bar, sigma_bar_inverse) != identity_matrix(2):
        raise ArithmeticError("Incorrect inverse scaling")
    if matmul(Gi, matmul(exponent_primal, Gi)) != D.gram:
        raise ArithmeticError("Exponent failed transport to the dual basis")
    G_sigma_bar = matmul(G, sigma_bar)
    return sigma_bar == transpose(sigma_bar), G_sigma_bar == transpose(G_sigma_bar), exponent_primal


def mass_witness():
    """A fixed half-shift, then a cross-term control with the same diagonal."""
    q = F(1, 16)
    shifted = mass_interval(F(1, 2), half_shift=True)
    centered = mass_interval(q)
    other = mass_interval(q**2)
    shift_lo, shift_hi = shifted[0]*other[0], shifted[1]*other[1]
    normalizer_checks = (F(1) < shift_lo, shift_hi < centered[0]*other[0])
    D = ((1, 0), (0, 2))
    E = ((1, 1), (1, 2))
    # In doubled coordinates these evaluate at (1/2,1) and (1/2,-1).
    def weights(form):
        return tuple(F(1, 2)**sum(v[i]*form[i][j]*v[j] for i in range(2) for j in range(2))
                     for v in ((1, 2), (1, -2)))
    return (normalizer_checks, off_diagonal(D), off_diagonal(E), weights(D), weights(E))


if __name__ == "__main__":
    print("Ordinary and metric symmetry, primal form:", covariance_witness())
    print("Normalizer and cross-term checks:", mass_witness())
