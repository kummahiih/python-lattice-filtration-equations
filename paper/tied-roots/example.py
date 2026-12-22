"""Chapter CCVI. Which marked lattices realize the same tied observation?"""
from fractions import Fraction

from lattice_filtration_equations.filter_arrows import sieve_network
from lattice_filtration_equations.population_counts import recover_counts
from lattice_filtration_equations.tied_roots import best, pair, recover


def main():
    q = Fraction(1, 46)
    xs = recover(5, q)
    worst, j = best(5, xs, ties_only=True)
    for x in xs:
        net = sieve_network(x, [5])
        family = recover_counts(net.frame, net.prefixes, (q, q))
        square = net.equations.stages["L1"].quotient_det_squared
        counts = family.with_quotient((5, "R"), square)
        if net.roots(5) != (q, q) or counts.population != net.mass:
            raise ArithmeticError("Marked quotient and recovered population disagree")
        print(f"N={x}, mass={net.mass}, squared covolume={square}, row {j} reads {pair(j, x)[0]}")
    print("Largest class after one more tie", worst)
    x, y = recover(5, Fraction(1, 72))
    print(f"One bit missed at row 5: {x} ({x:07b}) and {y} ({y:07b})")


if __name__ == "__main__":
    main()
