"""DSP II. Ordered reflection equations, Schur recovery and integral ports.

Coefficients are in increasing stage order, in both directions. The open
synthesis circuit exposes one old state per stage. Its transfer matrix acts
on columns. Lattice basis vectors, as in sampled_filter, are returned as rows.
"""
from collections.abc import Iterable
from fractions import Fraction

from .filter_equations import C, Circuit, Gate, Scalar, boundary, exact


def analysis_equation(ks: Iterable[Scalar]) -> Circuit:
    """FIR lattice. Expose both the forward and backward signals."""
    inputs = ("x",)
    gates = {"f0": Gate("wire"), "g0": Gate("wire")}
    term = C("x") * C("f0", "g0")
    f, g = "f0", "g0"
    for m, k in enumerate(map(exact, ks), 1):
        d, a, b = f"d{m}", f"a{m}", f"b{m}"
        u, v = f"f{m}", f"g{m}"
        gates.update({d: Gate("delay"), a: Gate("gain", k), b: Gate("gain", k),
                      u: Gate("sum"), v: Gate("sum")})
        term += C(g) * C(d)
        term += C(f) * (C(u) + C(b) * C(v)) + C(d) * (C(v) + C(a) * C(u))
        f, g = u, v
    outputs = (f, g)
    return Circuit(inputs, outputs, gates, boundary(term, inputs, outputs))


def synthesis_equation(ks: Iterable[Scalar], *, delayed: bool = False) -> Circuit:
    """Synthesis on (f_M, d_M, ..., d_1), optionally closing the delays.

    With delays, the driving input is f_M and the outputs are the reflected
    signal g_M and reconstructed signal g_0. For M=0 these coincide.
    """
    if type(delayed) is not bool:
        raise ValueError("delayed must be a boolean")
    coefficients = tuple(map(exact, ks))
    n = len(coefficients)
    inputs, outputs = (f"f{n}",), (f"g{n}",)
    gates = {"g0": Gate("wire")}
    term = C("f0") * C("g0")
    for m in range(n, 0, -1):
        k = coefficients[m-1]
        d, a, b = f"d{m}", f"a{m}", f"b{m}"
        u, v, g = f"f{m}", f"f{m-1}", f"g{m}"
        gates.update({a: Gate("gain", -k), b: Gate("gain", k),
                      v: Gate("sum"), g: Gate("sum")})
        term += (C(u) + C(d) * C(a)) * C(v) * C(b) * C(g) + C(d) * C(g)
        if delayed:
            gates[d] = Gate("delay")
            term += C(f"g{m-1}") * C(d)
        else:
            inputs += (d,)
            outputs += (f"g{m-1}",)
    if delayed and n:
        outputs += ("g0",)
    return Circuit(inputs, outputs, gates, boundary(term, inputs, outputs))


def peel(forward: Iterable[Scalar]) -> tuple[Fraction, ...]:
    """Recover the unique strict (|k| < 1) lattice of this declared order.

    The constant coefficient must be one. Keep trailing zeros, since they
    determine how many delay stages are present in the backward channel.
    """
    f = tuple(map(exact, forward))
    if not f or f[0] != 1:
        raise ValueError("the forward polynomial must start with one")
    ks = []
    while len(f) > 1:
        k = f[-1]
        if abs(k) >= 1:
            raise ValueError("no factorization with all |k| < 1")
        ks.append(k)
        f = tuple((x-k*y)/(1-k*k) for x, y in zip(f[:-1], reversed(f)))
    return tuple(reversed(ks))


def port_basis(ks: Iterable[Scalar]) -> tuple[tuple[int, ...], ...]:
    """Integral inputs of open synthesis with integral output, any rational k."""
    basis = [(1,)]
    for k in map(exact, ks):
        p, q = k.numerator, k.denominator
        beta = pow(p, -1, q)
        # d_m = q (beta f_m + q t), f_{m-1} = (1-p beta) f_m - p q t.
        # The previous basis starts with (1, tail). Other rows start with 0.
        tail = basis[0][1:]
        first = (1, q*beta) + tuple((1-p*beta)*z for z in tail)
        second = (0, q*q) + tuple(-p*q*z for z in tail)
        basis = [first, second] + [(0, *row) for row in basis[1:]]
    return tuple(basis)


def certify_synthesis(ks: Iterable[Scalar], rows: Iterable[Iterable[Scalar]]) -> bool:
    """Check a proposed open synthesis matrix by energy and signed equations.

    This check uses neither the circuit evaluator nor the port basis. The
    input and output order are those of synthesis_equation with delays open.
    """
    coefficients = tuple(map(exact, ks))
    if any(abs(k) >= 1 for k in coefficients):
        raise ValueError("the positive energy metric requires |k| < 1")
    n = len(coefficients) + 1
    matrix = tuple(tuple(map(exact, row)) for row in rows)
    if len(matrix) != n or any(len(row) != n for row in matrix):
        return False

    weights = [Fraction(1)]
    for k in reversed(coefficients):
        weights.append(weights[-1]*(1-k*k))
    columns = tuple(zip(*matrix))
    for j, column in enumerate(columns):
        for i in range(j+1):
            gram = sum(w*x*y for w, x, y in zip(weights, columns[i], column))
            if gram != (weights[j] if i == j else 0):
                return False
        # Run the *opposite* orientation on each unit input, starting at g_0.
        f = column[-1]
        for m, k in enumerate(coefficients, 1):
            d = int(j == n-m)
            if column[-1-m] != d + k*f:
                return False
            f += k*d
        if f != int(j == 0):
            return False
    return True


def main() -> None:
    from sympy import Matrix, diag
    from .crystal_filtration import canonical_small_filtration

    ks = peel((1, Fraction(3, 4), Fraction(1, 2)))
    print("reflection coefficients", tuple(map(str, ks)))
    kernel = synthesis_equation(ks).observe(1)
    rows = kernel.operator
    flipped = (tuple(-x for x in rows[0]), *rows[1:])
    print("signed certificate", certify_synthesis(ks, rows),
          "flipped output", certify_synthesis(ks, flipped))
    basis = Matrix(port_basis(ks))
    weights = diag(1, Fraction(3, 4), Fraction(9, 16))
    flag = canonical_small_filtration((basis*weights*basis.T).tolist())
    print("integral port index", kernel.integral_source().index,
          "canonical ranks", flag.vertices)


if __name__ == "__main__":
    main()
