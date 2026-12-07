# LXX. Assembly of the weak Weyl filtration

Source: pinned PDF pp. 126–128, 20.6, 20.7–20.13. The
argument below is structural, not an algorithm for finding
lattice vectors.

For a dominant tableau $P$, compose its elementary Pieri maps,
left on the accumulated module and trivially on the remaining
column factors. Process columns rightmost first. Let
$\widetilde R_P$ be the restriction of this map followed by
projection to the final Weyl module. Separately let $W$ be the
map with projection *between every step*, restricted at the end
to the Weyl submodule of the column tensor on the right.
These maps need not agree: only the relevant tests on highest
coefficients coincide.

For an equivariant map $A$ to this target let $\tau_A(x)$ take
the coefficient at the normalized highest tensor of
$A(p_\nu\otimes x)$. For an ambient column-increasing
tableau $T$, after step $i$ the accumulated weight is the
original highest weight plus the first $i$ column weights
of $T$. If this is not below the accumulated shape for $P$,
the intermediate output is zero by (20.1), whether or not
that step includes an orthogonal projection. For $T=P$
every step sends its highest flag combination to the next
highest tensor by 20.12(a). Thus the ambient evaluation vanishes
unless the column prefixes of $T$ are below those of $P$ and
equals one at $P$.

Now apply 20.10(a): a term of $b_Q$ has prefix weight at
least that of $Q$. A term can contribute only if
$Q\preceq P$; this implies the weak inequality in the
total refinement of 20.7. At $Q=P$, only the diagonal
term is possible. Thus $\tau_A(b_Q)=0$ when $Q$ is strictly
higher than $P$ in the total order, and $\tau_A(b_P)=1$,
for both $A=\widetilde R_P$ and $A=W$.

Fix a target. Testing against dominant tableaux of that
target gives a unitriangular matrix of occurrences. These
maps form a basis, since 20.8 gives its dimension. Those
indexed by tableaux strictly below $P$ lie in the subspace
$M_{\sqsubset P}$ of maps vanishing on semistandard
$b_Q$ at and above $P$. They exhaust it: in a nonzero
combination of basis maps the largest supported tableau
evaluates to its own nonzero coefficient. Projecting
$\widetilde R_P$ perpendicular to that subspace leaves the
same tests at and above $P$, and gives the unique perpendicular
map with those values: the difference of two would belong
to the subspace as well as being perpendicular to it.

The interleaved map $W$ differs from $\widetilde R_P$ by
a member of this subspace. The same perpendicular projection
of $W$ is therefore $R_P$. Its squared norm is bounded by
that of $W$. Before restriction on the right, the
interleaved maps have scalar adjoint composites; composing
them multiplies the Pieri scalars. Restricting replaces the
identity in the adjoint composite by an orthogonal projection
and cannot increase the scalar. Thus $\lVert R_P\rVert^2
\le\Pi(P)\le d(\nu)$.

In the tableau ordering used for this Gram–Schmidt calculation,
smaller equal-target tableaux come first. In the *filtration*
ordering they come last, as required for 20.6: the correction
belongs to later maps. Across targets, descending lexicographic
shape order puts a strictly smaller weight in dominance later.
Equal-target residual maps are pairwise orthogonal and nonzero
by Gram–Schmidt, different-target composites vanish by the
isotypic statement, and their common kernel is zero since they
span all relevant spaces of equivariant maps. More explicitly,
a nonzero common kernel would contain an irreducible summand
by complete reducibility, and a projection onto that summand
would be one of the maps which vanish on the kernel.
Consequently 20.6 applies and gives the weak Weyl filtration.
Its targets are below the ambient highest weight $\nu+\nu'$,
and its number of components is bounded by the count of all
semistandard tableaux of the right-hand shape, namely
$\dim V_{\nu'}$ by 20.8.

## Exact order-sensitive control

The upper test vector spans the kernel of the later (lower)
row. Reversing the Gram–Schmidt computation still produces
orthogonal rows, but makes the corrected lower row evaluate
nontrivially at the upper test vector. This checks the
order-sensitive linear algebra, not the representation input.
The local Lean slice checks cancellation of a scalar correction
on a later kernel only.

    >>> from lattice_filtration_equations.weak_weyl_assembly import assembly_control
    >>> c = assembly_control()
    >>> c["triangular_tests"], c["norms_squared"]
    (((1, 0), (1, 1)), (5, Fraction(1, 2)))
    >>> c["cross_zero"], c["agrees_on_later_kernel"], c["agrees_off_later_kernel"]
    (True, True, False)
    >>> c["reversed_cross_zero"], c["reversed_lower_test_at_upper"]
    (True, Fraction(-3, 5))

Run `python -m lattice_filtration_equations.weak_weyl_assembly`.

**Python example source:** [`weak_weyl_assembly.py`](../src/lattice_filtration_equations/weak_weyl_assembly.py)
