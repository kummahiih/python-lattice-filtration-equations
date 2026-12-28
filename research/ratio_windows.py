"""Generate exact intervals for the optional period-90 search in CCXXII."""
from lattice_filtration_equations.short_separators import grid_intervals

for q, indices in grid_intervals(90, 5, 10**12, max_denominator=7):
    print(q.numerator, q.denominator, indices[0], indices[-1])
