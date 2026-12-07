# LXVI. Weak duality on a saturated flag line

Start with $U=\mathbb Z^2$ and Gram matrix
$\mathrm{diag}(1/4,4)$ over $\mathbb Q$. For the row shape
$\nu=(2,1)$, there is one column of each of lengths one and
two. Each coordinate line with the full lattice gives a
shared-basis flag vector. These two vectors, with suitable signs,
give the product basis of $U\otimes\bigwedge^2 U$; therefore
they already span the full Weyl lattice for this example.
The top exterior factor has squared norm one. The two flag
axes thus have squared norms $1/4$ and $4$.

```py
>>> from lattice_filtration_equations.weak_duality import exact_control
>>> r = exact_control()
>>> r.flag_norm_squared
(Fraction(1, 4), Fraction(4, 1))
>>> r.form_integral, r.first_degree_factor, r.relative_bound
(True, Fraction(4, 1), Fraction(4, 1))
>>> r.other_axis_bound, r.nonintegral_form, r.nonintegral_relative_bound
(Fraction(1, 4), True, Fraction(1, 1))

```

The integral comparison form is the identity on the flag basis.
The relative Rayleigh quotient is a weighted mean of the two
diagonal ratios $4$ and $1/4$, so the uniform bound is attained
on the first coordinate flag. Using only the other unit flag
would give $1/4$, which is not a uniform bound. Using the
given metric itself as the comparison form gives relative
norm one but is not integral, so it cannot justify weak
duality. These are fixed supplied forms, not a way to find
forms meeting the theorem's premises.

## Theorem 15.12: transport a uniform flag bound to the line

In the [pinned paper, printed p. 100](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf),
let $\varphi$ be a totally positive definite integral form
on $L_\nu(U)$ with $\nu=\sum_g a_g\omega_g$. At every real
place $v$, assume that $\varphi_v(p,p)\le e^{\Omega_v}$ for
every real flag vector $p$ of unit norm in the induced
metric $T_v$. Fix a saturated chain $W_g$ with a member of
rank $g$ whenever $a_g\gt 0$. The conclusion is

$$
2\sum_g a_g\deg W_g\le \mathrm{mean}_v\Omega_v.
$$

By [15.11(b)](flag-lines-translation.md) there is a saturated
rank-one lattice $Y$ generated over the field by a flag vector,
with $\deg Y=\sum_g a_g\deg W_g$. That generator remains nonzero
at every real place; divide it by its positive $T_v$ norm to
get a real unit flag spanning $Y_v$. Homogeneity on the line
gives $\varphi_v\le e^{\Omega_v}T_v$ there. Restricting the
integral form to $Y$ preserves its integrality. The
[rank-one instance of 15.9(a)](integral-form-bounds-translation.md)
gives $2\deg Y\le\mathrm{mean}_v\Omega_v$, proving the formula.
The full relative operator norm bounds every unit vector, hence
every unit flag. Choosing its uniform logarithmic bound gives
the stated special case. The main hypothesis only needs flags,
not a bound on all unit vectors.

## Scope of the category and Lean checks

In the exact example, the same column residual as in 15.11
routes the length-one and length-two squared determinant factors
to the flag line. It does not derive integrality, the uniform
Rayleigh bound or the fact that the line is saturated. The
ordinary proof has the same product and line-restriction
calculation available.

The pinned
[upstream Lean file](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/WeylLattice/Duality.lean#L57-L114)
proves `weak_duality` and `weak_duality_opNorm`. The local
Lean slice combines a supplied flag-line degree equality with
the earlier rank-one image and dual degree comparison in a
common integer scale. It does not construct the saturated line
or prove the norm bound or integrality.

Run `python -m lattice_filtration_equations.weak_duality`.

**Python example source:** [`weak_duality.py`](../src/lattice_filtration_equations/weak_duality.py)
