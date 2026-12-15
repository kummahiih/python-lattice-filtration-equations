"""CLXXIII. Two-site shell data, coherent reference measurements and boundaries.

Integer weights at +1 and -1, with phases from fourth roots of unity.
The graphs record interfaces and edges only. Numerical operations are explicit.
"""
from category_equations import from_operator


def wiring():
    """Two circuits with the same exposed endpoints and different internal edges."""
    _, _, C = from_operator(lambda x, y: (x, y))
    obj, ref, out = C("object"), C("reference"), C("reading")
    coherent = (obj + ref) * C("mix") * out
    separate = (obj * C("power A") + ref * C("power B")) * out
    return coherent, separate


def _integers(*values):
    if any(type(x) is not int for x in values):
        raise ValueError("Expected integer data")


def amplitude(a, b, step):
    """Real and imaginary parts of a*i^step + b*i^(-step)."""
    _integers(a, b, step)
    return ((a+b, 0), (0, a-b), (-a-b, 0), (0, b-a))[step % 4]


def intensity(z):
    x, y = z
    _integers(x, y)
    return x*x + y*y


def coherent(z, reference):
    x, y = z
    u, v = reference
    _integers(x, y, u, v)
    return intensity((x+u, y+v))


def separate(z, reference):
    return intensity(z) + intensity(reference)


def recover(total, bare, aligned):
    """Use the signed shell total and quarter-turn intensities without/with +i."""
    _integers(total, bare, aligned)
    a, remainder = divmod(2*total + aligned - bare - 1, 4)
    b = total - a
    z = amplitude(a, b, 1)
    if remainder or intensity(z) != bare or coherent(z, (0, 1)) != aligned:
        raise ValueError("Inconsistent integer shell record")
    return a, b


def harmonic_extension(a, b):
    """Integer extension on a path of three equally spaced points."""
    _integers(a, b)
    m, remainder = divmod(a+b, 2)
    if remainder:
        raise ValueError("No integer midpoint")
    return a, m, b


def square_extension(boundary):
    """Fill a 3 by 3 square with its four-neighbour mean, when integral.

    Input and output are row-major. The eight inputs omit the centre.
    """
    rim = tuple(boundary)
    if len(rim) != 8:
        raise ValueError("Expected eight boundary values in row order")
    _integers(*rim)
    centre, remainder = divmod(sum(rim[i] for i in (1, 3, 4, 6)), 4)
    if remainder:
        raise ValueError("No integer centre")
    return rim[:4] + (centre,) + rim[4:]


def main():
    for a, b in ((3, 1), (1, 3)):
        z = amplitude(a, b, 1)
        bare, aligned = intensity(z), coherent(z, (0, 1))
        print((a, b), "total", a+b, "amplitude", z, "bare", bare,
              "aligned", aligned, "recovered", recover(a+b, bare, aligned))


if __name__ == "__main__":
    main()
