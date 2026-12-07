# LXXVI. The optimal flag and a minimal isotypic component

Source: 25.12–25.14, pinned PDF pp. 164–165, using 25.7–25.11
and the characteristic-zero Weyl classification. Use the
Hilbert–Mumford invariant criterion as an explicit input,
not as an output of a support computation.

By Definition 25.12, SL-semistability means that zero is
not in the Euclidean closure of the special-linear orbit.
Here the invariant criterion of Fact 25.13 will be used
for a different representation of the full general linear
group, with the paired vector and dual functional.

For any nonzero isotypic component of y^⊗j select an
equivariant projection to one copy that detects that vector.
The flag value starts at j||ξ||², cannot decrease under
that nonzero map, and is bounded above by the dot product
of its target highest shape and ξ⁺. Cauchy–Schwarz and
||ξ||>0 give ||λ′||≥j||ξ||. Strict dominance between
nonincreasing vectors of the same total implies strict
increase of norm: write the difference as a nonnegative
sum of simple roots with coefficients the prefix differences.
Its dot product against the lower nonincreasing vector is
nonnegative, and its own squared norm is positive. Thus
no nonzero component can lie strictly below jξ⁺. This does
not eliminate components incomparable in dominance.

To show the candidate actually occurs at some power,
clear denominators with a positive integer q, let λ=qξ⁺,
and choose the top flag vector p and the opposite-weight
functional χ normalized by χ(p)=1. Consider the pair
(y,χ) in the sum of the Weyl module and the dual λ module.
If a one-parameter subgroup contracted both, w(y)>0
and optimality would imply positive mixed flag pairing;
the top flag formula then gives w(p)>0 for this subgroup.
But a nonzero contraction χ(p) must pair opposite
exponents. Since all exponents of χ would be strictly
positive, some exponent of p is strictly negative. This
contradiction proves the Hilbert–Mumford hypothesis.

The resulting nonzero invariant polynomial has a nonzero
bihomogeneous piece at this pair. For degrees j and j′,
central scalar matrices impose j=q j′ because the module's
total degree is nonzero and the opposite factor's central
weight is −q times that degree. Positive total degree
therefore forces j and j′ both positive. Polarize the
first variables to obtain an equivariant map from the
j-fold tensor power into the j′-th symmetric power of
the λ module, viewing its vectors as polynomials on the
dual. Evaluating at χ detects only weight j′λ. All weights
of this symmetric power are at most j′λ, hence that
weight belongs only to its j′λ-isotypic part: any copy
containing it must have highest weight both above and
below it. The detector proves the input jξ⁺ component
is nonzero. The integer j is existential; no search,
quantitative bound, or construction of an invariant is
required for the filtration comparison.

## Exact controls

    >>> from lattice_filtration_equations.isotypic_flag import strictly_below, opposite_exponent_contributions
    >>> strictly_below((3, 1), (4, 0))
    True
    >>> strictly_below((4, 1, 1), (3, 3, 0)), strictly_below((3, 3, 0), (4, 1, 1))
    (False, False)
    >>> opposite_exponent_contributions((1, 2), (1, 2))
    ()
    >>> opposite_exponent_contributions((-2, 1), (2, 3))
    ((-2, 2),)
    >>> opposite_exponent_contributions((0, 1), (0, 2))
    ((0, 0),)

The first comparison checks strict dominance, not the
isotypic realization of any shape. The other tests show
the exact sign restriction on allowable contributions to a
dual pairing. In particular a zero exponent can pair with
itself and does not represent a contracted vector. The
Lean slice checks only the integer exponent sign, not
that an invariant exists.

Run `python -m lattice_filtration_equations.isotypic_flag`.

**Python example source:** [`isotypic_flag.py`](../src/lattice_filtration_equations/isotypic_flag.py)
