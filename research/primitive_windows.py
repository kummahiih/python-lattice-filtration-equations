"""CCXXIII. Emit period-90 windows for cutoff_scan.cpp windows."""
from lattice_filtration_equations.primitive_slopes import slope_windows

for q, indices in slope_windows(90, 5, 10**12, 14):
    print(q.numerator, q.denominator, indices[0], indices[-1])
