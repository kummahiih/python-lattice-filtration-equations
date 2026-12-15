# CLXIV — A prescribed canonical line at one prime

Suppose several two-step paths must use the same middle lattice. The [previous chapter](path-lattices.md) found the greatest sublattice satisfying a bound at a prime. We now ask for the smallest further index that gives a prescribed canonical line in the original metric **and keeps that bound**.

For a plane and one prime the answer takes just two candidates. Compute the geometric minimum inside the greatest compatible lattice. Either its unique minimizer works, or the next integer is the exact relative index. The test is a determinant divisibility condition.

## 1. Why the extra test matters

Use the [two identity routes](path-lattices.md#1-two-copies-of-the-identity) at 3. Their entrances are the two axes and their exits are $(1,1/27)$ and $(1,1)$. The two coefficients are $1,-1$. Keep the step limit 2 and give the original integer plane the fixed Gram matrix $\mathrm{diag}(9,4)$. Prescribe the vertical line.

The largest compatible lattice is $\Lambda=\mathbb Z e_1\oplus3\mathbb Z e_2$. Its axis lengths are 3 and 6. The vertical line becomes the proper canonical stage once the horizontal length strictly exceeds 6 in the rectangular family. The equality case gives no proper stage. The first possible horizontal multiplier is 3. But scaling just that axis by 3 raises the step cost beyond the allowed limit.

| Middle basis | Relative index in $\Lambda$ | Total index | Axis lengths | Worst step sum | First proper stage |
| --- | --- | --- | --- | --- | --- |
| $e_1,3e_2$ | 1 | 3 | 3 and 6 | 2 | horizontal |
| $2e_1,3e_2$ | 2 | 6 | 6 and 6 | 2 | none |
| $3e_1,3e_2$ | 3 | 9 | 9 and 6 | 3 | vertical |
| $4e_1,3e_2$ | 4 | 12 | 12 and 6 | 2 | vertical |

For the third row the first entrance has exponent 1 and its exit has exponent 2. In the last row the first entrance has exponent 0 because 4 is a unit at 3. The second path has cost 1 in both the first and last rows. The minimum over **all** sublattices, including skew ones, is 12.

```pycon
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.path_lattices import example, rebase_path
>>> from lattice_filtration_equations.one_prime_flags import control_middle_line
>>> from lattice_filtration_equations.chain_gauge import chain_gauge
>>> plane = Lattice("fixed plane", ((9, 0), (0, 4)))
>>> paths = example()
>>> ans = control_middle_line(3, plane, (0, 1), *paths, limit=2)
>>> ans.choice.lattice.columns, ans.generator
(((1, 0), (0, 3)), (0, 1))
>>> ans.geometric_minimum, ans.line_precision, ans.relative_index
(3, 0, 4)
>>> ans.index, ans.bound, ans.inclusion.is_isometric_embedding
(12, 2, True)
>>> def costs(m):
...     return chain_gauge(3, *(rebase_path(x, (((m, 0), (0, 3)),)) for x in paths)).step_bounds
>>> [costs(m) for m in range(1, 5)]
[(2, 1), (2, 1), (3, 0), (2, 1)]

```

These are step estimates. Rebasing preserves the two rational composites and their full exact equalizer. The change concerns the intermediate lattice and its metric flag.

## 2. The two possible indices

Let the ambient lattice be a Euclidean plane with fixed positive-definite metric. Use a finite nonempty family of rational weighted paths of length two, with common measured coordinate sets, prime $p$ and a feasible integer step limit $t$. All sublattices below have full rank. Write $R=\mathbb Z_{(p)}$. Let $\Lambda$ be the integer representative of the greatest compatible middle sublattice from [CLXIII, Section 4](path-lattices.md#4-a-common-middle-lattice-and-its-largest-feasible-sublattice). Every compatible integral sublattice lies in $\Lambda$, by localization followed by intersection with the ambient integer plane.

Let $v$ be primitive on the prescribed rational line **in $\Lambda$**. With $a=\langle v,v\rangle$ and $\Delta=\mathrm{covol}(\Lambda)$ put

```math
n=\left\lfloor a/\Delta\right\rfloor+1,
\qquad M_m=\mathbb Z v+m\Lambda .
```

In a basis $(v,w)$ of $\Lambda$, $M_m$ has basis $(v,mw)$ and index $m$. Define the following finite family in the coordinates of $\Lambda$. Take each entrance column $f$ and each row $h$ of the corresponding exit, with the path coefficient absorbed in the exit. Include the endomorphism $T=p^t f h$. All its entries belong to $R$ by the choice of $\Lambda$. Define

```math
q=\min_T v_p(\det(v,Tv)),
\qquad v_p(0)=+\infty .
```

The empty minimum is positive infinity. Changing the integral basis only multiplies the determinant by a unit. Reversing the sign of $v$ leaves it unchanged.

**One-prime formula.** There is a unique least-index sublattice realizing the requested proper canonical stage and the step limit. It is $M_m$ with

```math
m=\begin{cases}
n & v_p(n)\le q,\cr
n+1 & v_p(n)\gt q.
\end{cases}
```

Multiply $m$ by the ambient index of $\Lambda$ for the answer in the original plane. There is no restriction on prime factors of the total index.

**Geometric lower bound.** By [Corollary 5.3 of the published paper](theta-source-index.md#the-planar-line-with-local-constraints), if a sublattice has index $m$ and its intersection with the line is $\mathbb Z k v$, then $k\mid m$ and the criterion is $k^2a\lt m\Delta$. Recall the argument in [CXLVI](arithmetic-flag-control.md). The line length is $k\sqrt a$ and the orthogonal quotient length is $m\Delta/(k\sqrt a)$. The slopes must increase strictly. Both blocks have rank one. This proves $m\ge n$ and proves that every $M_m$ with $m\ge n$ realizes the line.

For $n\ge2$ and $m\le n+1$, a multiplier $k\ge2$ would give

```math
k^2 a/\Delta\ge4(n-1)\ge n+1\ge m.
```

Thus $k=1$. The lattice contains $v$ and $m\Lambda$ and must equal $M_m$ by index. For $n=1$, $\Lambda$ itself already works. This rules out a cheaper shear as well as a second minimizer.

**Arithmetic test.** By [CLXIII, Section 5](path-lattices.md#5-a-second-description-by-invariant-sublattices), the step condition is equivalent to stability under every $T$ after localization at $p$. Each $T$ already preserves $m\Lambda$ locally. It remains to check $Tv\in Rv+m\Lambda_R$, where $\Lambda_R=R\Lambda$. In the adapted basis this says that the transverse coordinate of $Tv$ is in $mR$. Up to a unit that coordinate is $\det(v,Tv)$. This proves the equivalence $v_p(m)\le q$.

If the test fails at $n$, then $p$ divides $n$. Therefore $n+1$ is a unit at $p$ and $M_{n+1}$ has the same localization as $\Lambda$. The geometric bound proves optimality and uniqueness. This proof applies to any finite family of locally integral endomorphisms on the base plane. The paths supply those endomorphisms and the greatest base lattice.

## 3. A nonunit can still pass

Use the entrance $f=e_2$ and the exit $h=(3,1)$ at limit 0 and prime 3. The composite is the identity. For the horizontal line $v=e_1$ the transverse determinant is 3, so $q=1$. In the metric $\mathrm{diag}(4,1)$ the geometric minimum 3 works. In $\mathrm{diag}(64,1)$ the geometric minimum 9 fails and 10 works. The value of $q$ describes the precision to which the line is invariant.

```pycon
>>> from lattice_filtration_equations.chain_gauge import KernelPath
>>> from lattice_filtration_equations.weighted_kernels import WeightedKernel
>>> line, middle = paths[0].steps[0].source, paths[0].steps[0].target
>>> route = KernelPath(1, (WeightedKernel(line, middle, ((0,), (1,))),
...                        WeightedKernel(middle, line, ((3, 1),))))
>>> for d in (4, 64):
...     r = control_middle_line(3, Lattice("plane", ((d, 0), (0, 1))), (1, 0), route)
...     print(r.line_precision, r.geometric_minimum, r.index)
1 3 3
1 9 10

```

## 4. A prime-power requirement changes existence

Return to the two identity paths with the denominator $p^d$, $d\ge1$, and the ordinary square metric. Prescribe the vertical line and a feasible limit $t\le d$. **No lattice of $p$-power index works.** Indeed the horizontal projection and the vertical intersection have generators $p^A$ and $p^B e_2$ with $A,B\ge0$. The covolume is $p^{A+B}$, so vertical instability forces $B\lt A$. The first entrance has exponent at least $A$ by projection. Applying its exit to $p^B e_2$ gives exponent $d-B$. Thus the first step sum is at least $d+A-B\gt t$, even with a shear. At $t=d+1$ the lattice with basis $p e_1,e_2$ works.

This also shows why the global index and local precision must be tracked separately. The extra integer in Section 2 can introduce a prime outside the original constraint.

## 5. Computation and scope

Run `python -m lattice_filtration_equations.one_prime_flags`. The [implementation](../src/lattice_filtration_equations/one_prime_flags.py) accepts a primitive integer direction in ambient coordinates, pulls back the metric and clears denominators of the inverse image of that direction. This gives a primitive vector in the compatible lattice. Indeed any common factor of its coordinates would also divide the chosen multiple of the primitive ambient vector, contradicting minimality. It reuses `minimum_index`, computes the determinants by $\det(v,Tv)=p^t\det(v,f)h(v)$, takes column Hermite form and rechecks the metric threshold, containment of the generator, index and actual step exponents. `line_precision=None` means positive infinity. `bound=None` retains the zero-operator convention of minus infinity.

The [tests](../tests/test_one_prime_flags.py) include a direct search through every ambient column Hermite basis up to the claimed minimum for seven small problems. The reference computes each canonical filtration with the induced metric and evaluates the rebased paths. It also checks signs, masses, zero maps, an acyclic family, rank restrictions and an infeasible bound.

[Lean](../lean/OnePrimeFlags.lean) checks the multiplicity exclusion after clearing the squared inequalities, the consecutive-index argument and a conditional minimum theorem. The concrete lattice, determinant, valuation and slope arguments are written proofs. This is a fixed-metric result for planar intermediate lattices at a single prime. It makes no claim about an automorphic lift or an optimal choice of the prescribed upstream level. A literature assessment of the combined problem remains open.
