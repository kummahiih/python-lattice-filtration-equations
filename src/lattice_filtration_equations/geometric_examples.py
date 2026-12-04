"""Small exact geometric examples; no plotting dependency."""
from sympy import pi
from .geometry import geometric_from_operator, geometric_lattice, t, s
from .geometric_analysis import simplify_geometry


def main():
    _, _, C = geometric_from_operator(2)
    a = C((1, 0))
    for label, term in (("square", a*t(a, pi/2)),
                        ("triangle", a*t(a, pi/3)),
                        ("rectangle", a*s(t(a, pi/2), 2))):
        L = geometric_lattice(term)
        print(label, L.gram, "Gram determinant:", L.determinant)
    print("simplified:", simplify_geometry(t(t(a, pi/6), pi/6)))


if __name__ == "__main__":
    main()
