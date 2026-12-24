# CCXIV — How do equal slopes merge in a tensor filtration?

[Python](../src/lattice_filtration_equations/tensor_grades.py) · [Tests](../tests/test_tensor_grades.py) · [Lean](../lean/LatticeFiltration/TensorGrades.lean) · [Research directions](../README.md#research-directions)

One lattice has two short axes and one long axis. Another has one
short axis and three long axes. In both, the short axes have length
one and the long axes have length two. How many directions enter the
tensor filtration at length two?

**Seven enter together.** Each of the two short axes in the first
factor pairs with each of the three long axes in the second. The one
long axis in the first also pairs with the one short axis in the
second. Both routes give length two. A filtration that admits the
first six before the seventh splits a tie.

## Count the jumps

Use orthogonal bases with Gram diagonals $(1,1,4)$ and $(1,4,4,4)$.
A **grade** is the quotient of a stage by the preceding stage. Its
rank counts the new directions. Label the short and long grades in
each factor by 1 and 2, respectively. A label denotes a whole grade,
even when several axes enter together.

| Pair of grades | Squared length | New directions |
| --- | ---: | ---: |
| Short × short (1, 1) | 1 | 2 × 1 = 2 |
| Short × long (1, 2) | 4 | 2 × 3 = 6 |
| Long × short (2, 1) | 4 | 1 × 1 = 1 |
| Long × long (2, 2) | 16 | 1 × 3 = 3 |

The **jump ranks** are 2, 7 and 3. The **stage ranks** are 0, 2, 9 and
12. This distinction matters whenever a grade has rank greater than one.

```pycon
>>> from lattice_filtration_equations.tensor_grades import quotient_data, tensor_grades
>>> def diagonal(xs):
...     return tuple(tuple(x if i == j else 0 for j in range(len(xs)))
...                  for i, x in enumerate(xs))
>>> A, B = diagonal((1, 1, 4)), diagonal((1, 4, 4, 4))
>>> quotient_data(A), quotient_data(B)
(((2, Fraction(1, 1)), (1, Fraction(4, 1))), ((1, Fraction(1, 1)), (3, Fraction(64, 1))))
>>> grades = tensor_grades(quotient_data(A), quotient_data(B))
>>> [(g.pairs, g.rank) for g in grades]
[(((1, 1),), 2), (((1, 2), (2, 1)), 7), (((2, 2),), 3)]
>>> [str(g.det_squared) for g in grades]
['1', '16384', '4096']

```

The second number in each input pair is the **squared covolume of
the quotient**. For three orthogonal axes of squared length four
it is $4^3=64$. The middle tensor quotient has squared covolume
$4^7=16384$, larger than the last quotient's $16^3=4096$.
Sorting raw determinants would put these two jumps in the wrong order.

## Compare slopes without taking roots

Write $(r,D)$ for a positive rank and a positive squared covolume.
The logarithmic slope is $\mu=-\log(D)/(2r)$. It decreases as the
normalized squared covolume $w=D^{1/r}$ increases. On equal-length
orthogonal axes, $w$ is their common squared length.

For a second grade $(s,E)$ the [tensor Gram determinant](tensor-geometry.md#1-ordinary-euclidean-tensors)
gives

```math
(r,D)\otimes(s,E)=(rs,D^s E^r),\qquad
(D^s E^r)^{1/(rs)}=D^{1/r}E^{1/s}.
```

Thus the two slopes add. To compare all products exactly, take $m$
to be the least common multiple of the **factor** grade ranks. For
each pair compute the rational number

```math
k_{ij}=D_i^{m/r_i} E_j^{m/s_j}.
```

This is the positive weight raised to the same power $m$ for every
pair. Increasing order and equality are preserved, including when
the weights themselves are irrational. In the first example $m=6$.
Both middle pairs give the key $4^6$.

For each distinct key $k$, add ranks and multiply squared covolumes.

```math
R_k=\sum_{k_{ij}=k}r_i s_j,\qquad
T_k=\prod_{k_{ij}=k}(D_i^{s_j} E_j^{r_i}),\qquad
T_k^m=k^{R_k}.
```

Here $R_k$ is the jump rank and $T_k$ its squared covolume.
Every pair contributes to exactly one key. Summing the ranks over the keys
therefore gives $(\sum_i r_i)(\sum_j s_j)$. Counting only distinct
products loses multiplicity. Counting every pair as a separate stage
invents intermediate stages.

### Check the chain independently

For this small example we can construct the whole Gram matrix and ask
the ordinary diagonal solver for the stages. The category equation
then records the inclusions between those stages.

```pycon
>>> from itertools import accumulate
>>> from lattice_filtration_equations import filtration_equations
>>> from lattice_filtration_equations.dual_examples import rational_filtration
>>> from lattice_filtration_equations.tensor_geometry import tensor_product
>>> from lattice_filtration_equations.transformations import Lattice
>>> model = tensor_product(Lattice("A", A), Lattice("B", B))
>>> direct = rational_filtration(model.materialize().gram)
>>> predicted = tuple(accumulate((g.rank for g in grades), initial=0))
>>> predicted, predicted == tuple(s.rank for s in direct)
((0, 2, 9, 12), True)
>>> [g.det_squared for g in grades] == [s.quotient_det_squared for s in direct[1:]]
True
>>> eq = filtration_equations(direct)
>>> sorted((eq.stages[a].rank, eq.stages[b].rank) for a, b in eq.chain_edges)
[(0, 2), (2, 9), (9, 12)]

```

The middle edge runs directly from rank 2 to rank 9. There is no
rank-8 stage. [CCX](tensor-filters.md#switch-the-middle-two-axes) shows
what can change if we keep only the orders of the factor grades.

## Which sublattice enters?

Suppose the supplied canonical flags have stages $A_i$ and $B_j$.
For a key $k$ take the sum inside the integral tensor product

```math
F_k=\sum_{k_{ij}\le k} A_i\otimes B_j.
```

Choose integral bases adapted to the two saturated flags. Each
summand is generated by a rectangle of basis tensors. The allowed
pairs form a lower set because the factor weights increase. Their
rectangles give exactly the basis tensors in the selected blocks.
Hence $F_k$ is saturated. Taking the quotient by the preceding stage
leaves one block for each pair with key $k$.

For the metric, project each factor vector off the earlier factor
stages. Expanding the tensor of the two projected vectors changes
the original tensor only by terms in earlier rectangles. The new
vector is orthogonal to every earlier rectangle, since at least one
factor index there is smaller. Distinct pairs at the same key are
also orthogonal after projection. This explains the product of
squared covolumes in a tied quotient.

Identifying this flag as canonical requires semistability of the
graded pieces. [Chen and Yuan, Corollary 7.3](https://arxiv.org/pdf/2611.28474v1#page=48)
gives the weighted tensor filtration for Hermitian bundles on a proper
adelic curve with Archimedean normalization over a countable field of
characteristic zero. See their [Lean result](https://github.com/YijunYuan/AdelicBostConjecture/blob/290aeed66c01138f66a39f50965bfb20d69da8b1/AdelicBostConjecture/Adelic/Induction/Bost.lean#L77-L89)
and the [research notes](../neighbors.md#from-weighted-factors-to-a-tensor-filtration).
For the following example we can check canonicality directly.

## A nonorthogonal tensor and a failed prediction

Take the two Gram matrices

```math
K=\begin{pmatrix}2&1\cr 1&5\end{pmatrix},\qquad
H=\begin{pmatrix}2&1\cr 1&2\end{pmatrix}.
```

In $K$ the squared norm is $2(x+y/2)^2+(9/2)y^2$. The first
coordinate line therefore gives the minimum two. It destabilizes
$K$ since $2^2\lt 9=\det K$. Projecting it out leaves $9/2$.
In $H$ a vector has squared norm
$2(x^2+xy+y^2)$, so the minimum away from zero is two.
Since $2^2\ge 3=\det H$, the binary criterion makes $H$ one
semistable grade of weight $\sqrt{3}$.

```pycon
>>> K, H = ((2, 1), (1, 5)), ((2, 1), (1, 2))
>>> quotient_data(K), quotient_data(H)
(((1, Fraction(2, 1)), (1, Fraction(9, 2))), ((2, Fraction(3, 1)),))
>>> prediction = tensor_grades(quotient_data(K), quotient_data(H))
>>> [(g.rank, str(g.det_squared)) for g in prediction]
[(2, '12'), (2, '243/4')]

```

In block order the tensor Gram has rows of blocks $(2H,H)$ and
$(H,5H)$. The first two basis vectors give $2H$. The second
quotient has Gram $5H-H(2H)^{-1}H=(9/2)H$. Both are positive
multiples of the same semistable form, in strictly increasing order
of normalized squared covolume. We can supply the coordinate flag
to the [independent flag checker](../src/lattice_filtration_equations/coupled_examples.py).

```pycon
>>> from lattice_filtration_equations.coupled_examples import certify_flag, units
>>> def check(second):
...     full = tensor_product(Lattice("K", K), Lattice("second", second))
...     return certify_flag(full.materialize().gram, units(4), (0, 2, 4))
>>> good = check(H)
>>> good.canonical, [q.det_squared for q in good.quotients] == [g.det_squared for g in prediction]
(True, True)
>>> good.cumulative_det_squared
(Fraction(1, 1), Fraction(12, 1), Fraction(729, 1))

```

Now replace $H$ by the diagonal form with entries 1 and 3.
It still has rank two and determinant three. If we keep treating it
as one grade, every determinant check above still agrees. But its
first axis violates semistability since $1^2\lt 3$.

```pycon
>>> B0 = diagonal((1, 3))
>>> bad = check(B0)
>>> bad.cumulative_det_squared == good.cumulative_det_squared
True
>>> bad.verify(), bad.increasing, bad.canonical
(True, True, False)
>>> [q.semistable for q in bad.quotients]
[False, False]
>>> [str(g.det_squared) for g in tensor_grades(quotient_data(K), quotient_data(B0))]
['2', '9/2', '6', '27/2']

```

The checker can reconstruct the proposed flag and confirm its slope
order even though both quotient blocks fail the semistability test.
Supplying the actual two grades of the diagonal factor recovers four
rank-one jumps. This is why the input must describe the successive
quotients of a verified flag when making a canonical prediction.

## Proof scope and replay

[Local Lean proofs](../lean/README.md#ccxiv--tensor-grades) work with
a list of weights and ranks in each factor and a supplied rule for
combining weights. They prove that grouping preserves the rank at
each weight and at every chosen cutoff, that each output weight occurs
once, and that the total rank multiplies. The formulas relating keys
to Euclidean metrics above are written arguments. The Lean model
does not verify the sorting code, the Python runtime or the general
tensor semistability theorem.

`quotient_data` uses the existing solver for rational diagonal and
binary forms. `tensor_grades` accepts nonempty lists of positive
integer ranks and positive integer or `Fraction` squared covolumes.
It keeps repeated positions distinct. It returns grade data only.
The default limits are 4,096 pairs and a conservative one-million-bit
bound per power product. Large common exponents can exceed the bound
even for a small number of grades.

```bash
python -m lattice_filtration_equations.tensor_grades
python -m doctest -v doc/tensor-grades.md
python -m unittest discover -s tests -p test_tensor_grades.py -v
lake build
lake env leanchecker -v LatticeFiltration.TensorGrades
```
