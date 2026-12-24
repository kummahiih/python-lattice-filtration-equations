# CCXVIII — What does a projected flag forget about its Voronoi cell?

[CCXVII §9](shifted-sections.md#96-identical-arithmetic-different-canonical-flags) · [Certificate](../src/lattice_filtration_equations/planar_voronoi.py) · [Examples](../src/lattice_filtration_equations/planar_examples.py) · [Lean scope](../lean/README.md#ccxviii--planar-voronoi-cells) · [Primary sources](../neighbors.md#planar-voronoi-cells-and-projected-quotients)

In the integer plane with metric $\mathrm{diag}(2,7)$, keep the generator
$(4,0)$ and move the second generator from $(0,2)$ to $(2,2)$.
The horizontal section and the projected quotient stay fixed. Both
lattices admit a common adapted basis with the ambient lattice.
What happens to the worst rounding error?

**Its square drops from 15 to 81/7.** The rectangular cell becomes a
hexagon. It loses four corners but gains two tips. Even the mean
squared error drops, from 5 to 101/21. The first lattice has a
vertical canonical line. The second is semistable.

![Ambient coordinate polygons for the quarter and half shifts over the common projected rectangle](images/planar-voronoi.svg)

The dashed rectangle is the product of the inherited cells. The
drawing uses the original integer axes. To see Euclidean shapes,
stretch the axes by $\sqrt{2}$ and $\sqrt{7}$ respectively.

## 1. Six inequalities, including the redundant ones

Use coefficient columns in a lattice basis $u,v$. A change of basis
with matrix $B$ sends new coordinates to old ones and pulls the Gram
matrix back to $B^tGB$. Apply the [binary Gauss reduction](../lean/GaussReduction.lean)
used by the canonical solver, swapping the shorter vector first and
subtracting a nearest integral multiple when the mixed entry is too
large. Each such shear strictly decreases the sum of squared lengths.
A swap is followed by a shear or termination. Clearing the metric
denominators makes descent discrete. Negate the second vector if needed.

In the resulting chart write

```math
G=\begin{pmatrix}a&-r\cr-r&c\end{pmatrix},
\quad 0\le 2r\le a\le c,\quad a\gt0,\qquad
p=a-r,\quad q=c-r,\quad D=ac-r^2=pq+pr+qr.
```

The origin beats or ties every lattice point precisely on

```math
V(G)=\bigcap_{w\in\mathbb Z^2\setminus\lbrace0\rbrace}
\lbrace x\in\mathbb R^2: 2x^tGw\le Q(w)\rbrace.
```

The three **conorms** are the negatives of the pairwise products
of the obtuse superbase $u,v,-u-v$. They are ordered $r\le p\le q$.
Write $Q(x)=x^tGx$ and $d=Q(u+v)=p+q$. With $X=2\langle x,u\rangle$
and $Y=2\langle x,v\rangle$, the closed cell is exactly

```math
\lvert X\rvert\le a,\qquad
\lvert Y\rvert\le c,\qquad
\lvert X+Y\rvert\le d.
```

These are the bisectors for the signed vectors $u,v,u+v$. With positive
mixed entry replace the sum by the difference in the original basis.
The assertion actually holds for **any** positive definite basis with
$p,q,r\ge0$, without ordering. The following two proofs cover every
integer vector. Testing a large box alone would leave a gap.

**Superbase proof.** Write a lattice vector as an integer combination
of the three superbase vectors. Subtract the smallest coefficient from
all three, leaving the sum unchanged. Read the nonnegative coefficients
in layers. Each nonempty layer is a proper subset, hence sums to one
of the six vectors. The subsets are nested. For nested sets, write
the larger sum as minus the sum over its complement. All products
between the smaller set and this complement are nonpositive, so layer
sums have nonnegative mutual products. Adding their inequalities gives

```math
2\langle x,w\rangle\le\sum_i Q(w_i)\le Q(w),
\qquad w=\sum_i w_i.
```

Expanding $Q(x-w)$ gives precisely the nearest-origin test. The reverse
implication follows by testing the six vectors themselves.

**Integer-coordinate proof.** The intervals centered at $0,X,-Y$
with radii $r,p,q$ meet pairwise by the three bands. Their largest
lower endpoint lies in all three. Calling it $T$, put $P=X-T$ and
$U=Y+T$. For integers $m,n$,

```math
\begin{aligned}
mX+nY &= mP+nU+(m-n)T\cr
&\le p\lvert m\rvert+q\lvert n\rvert+r\lvert m-n\rvert\cr
&\le pm^2+qn^2+r(m-n)^2=Q(mu+nv).
\end{aligned}
```

When all conorms are positive, equality forces each of $m,n,m-n$
to be zero or a signed unit. This leaves only the six candidates
and zero. At $r=0$ the two other signed diagonals can also touch a
corner. They contribute no edges.

**Sharp sign condition.** If $r\lt0$, the feasible point $(X,Y)=(a,-c)$
violates the inequality for $u-v$. If $p\lt0$, then $a+d\lt c$ and
$(a,d-a)$ is feasible but violates the inequality for $2u+v$ because
$\langle u,u+v\rangle=p$. Exchange the axes for $q\lt0$.
Here $X,Y$ range freely since $D\gt0$. Thus the three nonnegative
conorms are necessary as well as sufficient for this choice of six.

## 2. Facets, vertices and area

A relevant vector here means a **facet** vector. A single tight point
does not qualify. Intersect each positive boundary with the other bands.

| Boundary | Free interval | Length in this parameter | Facet iff |
| --- | --- | --- | --- |
| $X=a$ | $-c\le Y\le c-2r$ | $2q$ | $q\gt0$ |
| $Y=c$ | $-a\le X\le a-2r$ | $2p$ | $p\gt0$ |
| $X+Y=d$ | $a-2r\le X\le a$ | $2r$ | $r\gt0$ |

Negation supplies the opposite edges. With a reduced basis only $r$
can vanish. It gives a rectangle, square exactly when $a=c$.
Otherwise the cell is a centrally symmetric hexagon. Neither equal
basis lengths nor $2r=a$ removes an edge. At both equalities the
hexagon is regular. Conversely a regular hexagon has equal distances
to all facets, forcing $a=c=d$. In an unordered obtuse chart any one
zero conorm gives a rectangle after permuting the superbase. Two zeros
would force zero determinant.

The three successive corners in the doubled dual coordinates are
$(a,-c),(a,c-2r),(a-2r,c)$. Apply $G^{-1}/2$ and set

```math
h=\frac{cp}{2D},\quad k=\frac{aq}{2D},\qquad
x=(h,-k),\quad y=(1-h,k),\quad z=(h,1-k).
```

The positive cycle is $x,y,z,-x,-y,-z$ with consecutive repeats removed.
The three successive edge sums are $u,u+v,v$. The corresponding
determinants of consecutive vertices are

```math
\det(x,y)=\frac{aq}{2D},\quad
\det(y,z)=\frac{dr}{2D},\quad
\det(z,-x)=\frac{cp}{2D}.
```

Their sum is one since $aq+dr+cp=2D$. Each cone triangle contributes
half its determinant, with an equal contribution opposite. Thus the
**coordinate area is one**. The Euclidean coordinate map has absolute
Jacobian $\sqrt D$, giving area $\sqrt D$, the lattice covolume.
Independently, nearest points exist by discreteness and boundedness of
balls. Translates cover and overlap only on bisectors, a null set.
This makes the cell a fundamental region.

## 3. Covering and the second moment

Write $R=\rho^2$ for the squared covering radius and $M$ for the
mean squared error. The covering radius is the greatest distance to
the lattice, attained on this closed cell. Strict convexity bounds
$Q$ by its maximum on the vertices, with strict inequality on every
nontrivial convex combination of distinct maximizers. Substitution
gives the **same** value at all vertices. Put $S=p+q+r$ and $J=pqr$.

```math
R=\frac{acd}{4D}=\frac14\left(S-\frac JD\right),
\qquad r_{\mathrm{pack}}^2=\frac a4.
```

The packing formula uses the shortest-vector bound in a reduced
basis. The covering formula only requires the obtuse chart. The
triangle computation below explains why the sign of the correction
changes for the mean.

For a positive triangle with endpoints $0,x,y$, substitute $sx+ty$
on the standard simplex. Integrating first from $t=0$ to $1-s$
and then from $s=0$ to 1 gives integrals of $1,s^2,st,t^2$ equal
to $1/2,1/12,1/24,1/12$. The mixed term occurs twice. Thus

```math
\int_{\triangle(0,x,y)}Q(w) dw
=\frac{\det(x,y)}{12}\left(Q(x)+\langle x,y\rangle+Q(y)\right).
```

Here and below use **coordinate** measure inside the polygon.
Reversing the vertices negates the oriented weight. With a general
third vertex, replace the parenthesis by the sum of all three
squared norms and all three unordered pair products, by expanding in
barycentric coordinates. The determinant becomes the determinant of
the two edge differences. Internal directed edges cancel, so the
same result follows from any positive triangulation.

For an edge with endpoint sum $w$, both squared norms equal $R$. The parenthesis is $R+Q(w)/2$. Pairing opposite triangles and
using the determinants from §2 gives

```math
M=\int_{V(G)}Q(x) dx
=\frac R6+\frac{a^2q+d^2r+c^2p}{24D}
=\frac1{12}\left(S+\frac JD\right).
```

Indeed $acd=SD-J$ and the weighted sum of squares is $SD+3J$.
Thus $3M-R=J/(2D)$ detects rectangularity by equality.
For the coordinate tensor $C=\int xx^t dx$, each edge contributes

```math
\frac{\det(x,y)}{24}
\left(2xx^t+xy^t+yx^t+2yy^t\right),\qquad
M=\mathrm{tr}(GC).
```

Central symmetry gives zero centroid. In Euclidean measure the
integral is $\sqrt D M$. With volume $V$ and rank $n$, use
[CXXVII](quantization.md)'s convention

```math
G(L)=\frac{\int_{V(L)}\lVert w\rVert^2 dw}{n V^{1+2/n}}
=\frac{M}{2\sqrt D}\quad\text{in rank two}.
```

The last integral uses Euclidean volume. For rational input, all
coordinates, tensor entries, squared radii and $M$ are rational.
Lengths, covolume, Euclidean integral and normalized moment can be
irrational. Their squares are rational. The API reuses the positive
root representation of CXXVII.

**Transport.** For a typed integral isometry onto another lattice
with matrix $B$, the metric relation and unimodularity biject the
entire families of inequalities. Vertices and vectors map by $B$,
normals by $B^{-t}$, and the coordinate tensor by $C\mapsto BCB^t$.
Reverse cyclic order for negative determinant. Orthogonal changes of
ambient Euclidean frame preserve all the scalar quantities.
Multiplying the Gram by $\lambda\gt0$ leaves the coordinate polygon
and tensor fixed. Lengths scale by $\sqrt\lambda$, Euclidean area,
squared radii and mean by $\lambda$, and the Euclidean integral by
$\lambda^2$. The normalized moment stays fixed.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.planar_voronoi import planar_voronoi
>>> from lattice_filtration_equations.transformations import Lattice, change_basis
>>> def cell(a,b,c):
...     return planar_voronoi(Lattice("L", ((a,b),(b,c))))
>>> for a,b,c in [(1,0,1), (1,0,4), (2,-1,2), (3,-1,5)]:
...     v = cell(a,b,c)
...     print(len(v.facets), v.packing_squared, v.covering_squared,
...           v.mean_squared_error, v.normalized_second_moment.radicand)
4 1/4 1/2 1/6 1/144
4 1/4 5/4 5/12 25/2304
6 1/2 2/3 5/18 25/3888
6 3/4 45/28 53/84 2809/395136
>>> [len(cell(2,-t,7).facets) for t in (1, F(1,10**60), 0)]
[6, 6, 4]
>>> v.verify(v.lattice), v.coordinate_area, v.conorms
(True, Fraction(1, 1), (Fraction(1, 1), Fraction(2, 1), Fraction(4, 1)))
>>> scaled = cell(21,-7,35)
>>> scaled.euclidean_integral_squared == 7**4*v.euclidean_integral_squared
True
>>> scaled.normalized_second_moment.compare(v.normalized_second_moment)
0

```

In the triangular example the normalized moment is $5/(36\sqrt3)$.
Keeping just the two basis strips admits $(1,1)$, with squared norm
2 instead of the true maximum $2/3$. Keeping just one strip pair
makes the candidate unbounded.

## 4. Which data recover the lattice?

**Unmarked recovery.** The three numbers $D,R,M$ determine the
Euclidean plane lattice up to isometry. By §3 the roots, including
multiplicity, of

```math
T^3-(6M+2R)T^2+DT-D(6M-2R)
```

are exactly the conorms. Sort them as $r\le p\le q$ and reconstruct
the displayed Gram in §1. In particular the shortest squared length
is $p+r$. The canonical solver inserts its line exactly when
$(p+r)^2\lt D$, comparing the line and whole log-covolume slopes.
At equality the slopes merge. This recovers the isometry type and
rank profile. It does not choose an arrow between named charts, or
locate the line in an external ambient lattice.

The radius and covolume **alone** can even miss a change in rank.
The following pair was found by matching the determinant and product
of the three squared facet-vector lengths for integer conorm triples.
Both have $D=2021$ and $acd=159390$. The first shortest squared
length is 45, the second is 33. Their squares straddle 2021.

```pycon
>>> from lattice_filtration_equations.dual_examples import rational_filtration
>>> def ranks(v):
...     return tuple(s.rank for s in rational_filtration(v.lattice.gram))
>>> for v in (cell(45,-7,46), cell(33,-16,69)):
...     print(ranks(v), v.lattice.det_squared, v.covering_squared, v.mean_squared_error)
(0, 2) 2021 79695/4042 30023/4042
(0, 1, 2) 2021 79695/4042 94111/12126

```

**A marked line.** Let the first generator span a primitive section
$A$ and project orthogonally to the quotient $B$. The squared steps
are $a,D/a$. The product has squared radius $(a+D/a)/4$ and mean
$(a+D/a)/12$. Suppose the marked generator belongs to the displayed
obtuse superbase, without requiring the Gauss ordering. Put $t=pr$.
Subtracting the formulas in §3 gives

```math
4(R_{\mathrm{prod}}-R)=\frac{t(2D-t)}{aD},
\qquad 12(M_{\mathrm{prod}}-M)=\frac{t^2}{aD}.
```

Since $D=aq+t$, both right sides increase strictly for $0\le t\le D$.
For the first use $t(2D-t)=D^2-(D-t)^2$. Either gap, together with
the two projected metrics, recovers $t$, hence $q$ and the unordered
pair $p,r$ from their sum and product. Swapping them corresponds to
replacing $v$ by $-u-v$, fixing the marked generator. This gives
**marked recovery**. It always applies to a proper canonical line
by taking the reduced basis. It also applies to the inherited lines
in §5. It need not apply to an arbitrary long primitive generator.

Both gaps vanish just when one incident conorm is zero, equivalently
when there is an orthogonal integral lift. For a strict canonical
line, an integral change of the second generator and a sign choice
give $0\le r\le a/2$. Half a horizontal step gives the greatest
possible improvements at fixed $a,D$ in this family.

**Beyond the displayed chart.** For any primitive filtration, embed
the successive projected lattices in their orthogonal subspaces.
Let $P$ be the Cartesian product of their closed cells. Reducing the
last quotient first, lifting the chosen lattice point and continuing
inside the previous stage puts every vector in a translate of $P$.
Away from boundaries the quotient reductions determine that translate
uniquely by induction. Hence $P$ is a fundamental region. The maximum
and mean of the squared norm there are the sums of the corresponding
grade values. The nearest-lattice distance is periodic and never
exceeds the norm on $P$. Consequently

```math
R(L)\le\sum_i R(L_i/L_{i-1}),\qquad
M(L)\le\sum_i M(L_i/L_{i-1}).
```

The product and lattice have the same covolume, so their normalized
moments compare in the same direction. Grade normalized moments do
not simply add. For a single semistable grade these comparisons are
tautologies. For a strict flag, equality of **means** forces every
point of $P$ into the true cell. Otherwise continuity gives a positive
volume of strict improvement. Inclusion and equal volume give equality
of these closed convex bodies with interior.

The product is the true cell **iff the flag splits orthogonally over
the integers**. Splitting suffices by separated distances. Conversely
a facet determines its lattice neighbor uniquely, twice the foot of
the perpendicular from zero onto its supporting hyperplane. This
uses local finiteness of the inequalities on a bounded neighborhood
(by Cauchy, only vectors of at most twice its radius can intervene).
Facet neighbors generate the lattice. Join an interior point to a
generic interior point of another translate, avoiding codimension-two
faces, and add the finitely many facet crossings. Apply this to both
the product lattice and $L$. Equal cells give the same generating
neighbors in the same orthogonal subspaces, proving the claim.

In a plane, equality of **radii** also forces splitting for any
primitive line. At a maximizer reduced into $P$, both intervals
must be at endpoints. The two nearest quotient layers tie vertically.
In each layer the horizontal residual must be half a step modulo
the section. Thus the offset between layers is integral. Section 7
shows why this argument depends on a line having only one farthest
class modulo the lattice.

## 5. All four index-eight planes

Use ambient coefficients $(x,y)$ with squared norm $2x^2+7y^2$.
The columns $U=(4,0)$ and $W=(k,2)$ generate $M_k$. Each has Gram

```math
G_k=\begin{pmatrix}32&8k\cr8k&28+2k^2\end{pmatrix},
\qquad D=896,\qquad \sqrt D=8\sqrt{14}.
```

The inherited horizontal and vertical steps have squared lengths
32 and 28. Their reverse order rules out the inherited flag as a
canonical flag here. For 0 and 2, [CCXVII §9](shifted-sections.md)
also gives the same whole and graded exponent multisets, primary
orders, vanishing shifted defects and integral adaptation. The
geometric distinction survives every one of these tests.

```pycon
>>> from lattice_filtration_equations.planar_examples import index_eight
>>> cases = [index_eight(k) for k in range(4)]
>>> for case, v in cases:
...     print(case.exponents, case.defects(1), case.square_gap, ranks(v),
...           len(v.facets), v.covering_squared, v.mean_squared_error)
(1, 2) (0, 0) 0 (0, 1, 2) 4 15 5
(0, 3) (0, 1) 4 (0, 2) 6 345/28 137/28
(1, 2) (0, 0) 0 (0, 2) 6 81/7 101/21
(0, 3) (0, 1) 4 (0, 2) 6 345/28 137/28
>>> for case, v in cases[::2]:
...     print(case.comparison.graded, tuple(map(int, case.comparison.right_quotients)),
...           case.integral_frame is not None, v.normalized_second_moment.radicand)
(-2, -1) (32, 28) True 25/3584
(-2, -1) (32, 28) True 10201/1580544

```

For all four rows divide the reported mean by $16\sqrt{14}$ to get
the normalized second moment. Rows 1 and 2 have equal canonical rank
profiles and different values of both errors. The semistable rows
have one **canonical** grade, so the common rectangle refers to the
**inherited** flag. For row 0 the true canonical order starts vertically.

**Bisectors and incidences.** The horizontal pair gives $\lvert x\rvert\le2$.
For each listed upper neighbor $(s,2)$ use the band

```math
\lvert 4s x+28y\rvert\le 2s^2+28.
```

The two ends of the band correspond to opposite vectors. The following
table uses ambient coordinates, in the order obtained by mapping the
certificate vertices through the generator matrix. Append their negatives
in the same order. The last column gives the vector for each successive
edge starting at vertex 0, up to half a turn. Negate that list for the
remaining edges. This specifies both endpoints of every facet.

| $k$ | Values of $s$ | First half of cycle | First half of edge vectors |
| --- | --- | --- | --- |
| 0 | 0 | $(-2,-1),(2,-1)$ | $-W,U$ |
| 1 | 1, −3 | $(-2,11/14),(-2,-11/14),(1,-17/14)$ | $-U,-W,U-W$ |
| 2 | 2, −2 | $(-2,5/7),(-2,-5/7),(0,-9/7)$ | $-U,-W,U-W$ |
| 3 | 3, −1 | $(-2,11/14),(-2,-11/14),(-1,-17/14)$ | $-U,-W,U-W$ |

For example, row 2 has $\lvert 2x+7y\rvert\le9$ and
$\lvert -2x+7y\rvert\le9$ in addition to the vertical sides.
At the product corner $(2,1)$ the first left side is 11.
At $(0,9/7)$ the full cell protrudes above the product. Neither
contains the other. Here are the same vertices and edge indices
in the **generator chart**, with 28 clearing the denominators.

```pycon
>>> w = cases[2][1]
>>> [tuple(int(28*t) for t in x) for x in w.vertices]
[(-19, 10), (-9, -10), (9, -18), (19, -10), (9, 10), (-9, 18)]
>>> [(f.vector, f.incidence) for f in w.facets]
[((1, 0), (3, 4)), ((1, -1), (2, 3)), ((0, -1), (1, 2)), ((-1, 0), (0, 1)), ((-1, 1), (0, 5)), ((0, 1), (4, 5))]

```

**Glue and the moment tensor.** In the common block lattice generated
by $(4,0),(0,4)$ the two enlargements use different order-two subgroups.
The half-vertical class gives row 0. The half-diagonal class gives
row 2. Intersect the block cell with the inequalities for all vectors
in the added coset to obtain the enlarged cell. An index alone cannot
specify which cuts occur. This block cell is larger than the projected
rectangle above.

```pycon
>>> from lattice_filtration_equations.glue_extension import Enlargement
>>> from lattice_filtration_equations.advanced_examples import matmul, transpose
>>> block = Lattice("K", ((32,0),(0,112)))
>>> for v, k in [((0,1),0), ((1,1),2)]:
...     e = Enlargement.from_generators(block, "M", 2, (v,))
...     print(sorted(e.glue()), e.lattice == cases[k][1].lattice)
[(0, 0), (0, 1)] True
[(0, 0), (1, 1)] True
>>> def ambient_tensor(k):
...     b = ((4,k),(0,2))
...     return matmul(b, matmul(cases[k][1].second_moment, transpose(b)))
>>> [ambient_tensor(k)[0][1] for k in range(4)]
[Fraction(0, 1), Fraction(-1, 14), Fraction(0, 1), Fraction(1, 14)]

```

Reflection exchanges rows 1 and 3. Their scalar invariants agree,
while the mixed moment in the marked ambient axes changes sign.
Its vanishing in row 2 cannot certify splitting.

## 6. Moving the metric, keeping the arithmetic

Now take $\mathrm{diag}(1,z)$ with $z\gt1$. For a nearest horizontal
residue of magnitude $\delta=0,1,2,1$ respectively, use that lift and
choose its sign to make the mixed entry nonpositive. Then

```math
a=16,\quad r=4\delta,\quad c=4z+\delta^2,\quad
D=64z,\quad p=16-4\delta,\quad q=4z+\delta^2-4\delta.
```

Both $p$ and $q$ are positive throughout. This basis can fail the
Gauss order, yet §1 applies. Thus **the same ambient neighbors and
incidences persist on the entire open range**. For each upper
neighbor use $\lvert sx+2zy\rvert\le(s^2+4z)/2$. The horizontal pair
stays fixed. At the excluded endpoint $z=1$ the half shift loses
one pair since $q=0$.

For exact errors insert $t=4\delta(16-4\delta)$ into §4 with
product values $(16+4z)/4$ and $(16+4z)/12$. Scaling these metric
values by two at $z=7/2$ gives the preceding table. The gaps increase
from the rectangular to the quarter to the half shift.

By [§9.6](shifted-sections.md#96-identical-arithmetic-different-canonical-flags)
the shortest squared length is $\min(16,4z+\delta^2)$.
A coefficient of magnitude at least two on the second generator
already costs more than 16 vertically. Semistability is equivalent to

```math
\min(16,4z+\delta^2)^2\ge64z
\quad\Longleftrightarrow\quad
z\le4\quad\text{and}\quad 4(\sqrt z-1)^2\ge4-\delta^2.
```

| Residue magnitude | Semistable range within the domain | Canonical line below the range |
| --- | --- | --- |
| 0 | $z=4$ | vertical |
| 1 | $7/4+\sqrt3\le z\le4$ | $(1,2)$ or $(-1,2)$ according to the residue |
| 2 | $1\lt z\le4$ | none |

Above 4 the horizontal line is canonical in every case. The finite
thresholds inside the domain belong to the semistable range. In
particular the irrational lower threshold for the quarter shift
changes the filtration without changing a single facet. The following
two **rational** inputs bracket it by the integer comparison above.

```pycon
>>> for z in [F(3482,1000), F(3483,1000), 4, F(401,100)]:
...     _, v = index_eight(1, ((1,0),(0,z)))
...     print(z, ranks(v), sorted(v.relevant_vectors))
1741/500 (0, 1, 2) [(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)]
3483/1000 (0, 2) [(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)]
4 (0, 2) [(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)]
401/100 (0, 1, 2) [(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)]

```

## 7. A sharp limitation in rank three

Start from the triangular plane in §3. Write $u=(2/3,1/3)$ and
$t=(1/3,2/3)$ in its basis. Adjoin a layer generator with horizontal
offset $t$ and perpendicular height 2. The Gram and an exact check are

```pycon
>>> from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
>>> from lattice_filtration_equations.euclidean_minima import closest_point
>>> from lattice_filtration_equations.transformations import prefix_quotient
>>> layer = Lattice("layer", ((2,-1,0),(-1,2,1),(0,1,F(14,3))))
>>> canonical_small_filtration(layer.gram).vertices
(0, 2, 3)
>>> prefix_quotient(layer, 2, "line").lift
((Fraction(-1, 3),), (Fraction(-2, 3),), (Fraction(1, 1),))
>>> closest_point(layer, (F(1,2),0,F(1,2))).distance_squared
Fraction(5, 3)

```

The triangular section is semistable and its squared covolume per
rank in geometric mean is $\sqrt3\lt4$, the squared quotient step.
This is the actual canonical flag by the semistable-grade criterion.
The displayed lift is nonintegral. Nevertheless the point with
horizontal coordinate $u$ at height 1 meets the product upper bound
$2/3+1$. The nearest two layers have residuals $u$ and $u-t$,
both deep vertices. All other layers cost at least 9 vertically.
Thus radius equality coexists with strictly smaller mean.

**Proposed CCXIX.** Develop an exact calculation for a semistable
planar grade followed by a line. Test which translated deep vertices
coincide, then integrate the cost of choosing between two neighboring
layers on the common refinement of two planar cells. The
[research handoff](continuation-prompt.md#planar-cells-and-the-next-layer)
gives the reduction and test targets.

## 8. Category equations with a metric check

Reduce two charts independently. Map the first reduced chart to the
second by reconstructing, following the given isometry, then applying
the inverse of the second reconstruction. The resulting square
compares two typed paths including an orientation reversal.

```pycon
>>> from lattice_filtration_equations.planar_examples import reduction_diagram, product_diagram
>>> f = change_basis(w.lattice, ((3,1),(1,0)), "N")
>>> d, term = reduction_diagram(f)
>>> sorted((e.source, e.sink) for e in term.operations)
[('M_red', 'M'), ('N', 'M'), ('N_red', 'M_red'), ('N_red', 'N')]
>>> d.prove_paths(("N_red","N","M"), ("N_red","M_red","M")).verify(d)
True
>>> n = planar_voronoi(f.source)
>>> moved = n.transport(f)
>>> moved.vertices == w.vertices, set(moved.facets) == set(w.facets)
(True, True)
>>> moved.transport(f.inverse()) == n
True

```

For a marked first generator compare the section $A$, quotient $B$,
product $P$ and full lattice $L$. The map from product to lattice
chooses an integral lift for the quotient unit. Both triangles
commute for every lift. The following two presentations give the
same graph **within each diagram**, and we check the edge maps
separately. The upstream connector belongs to one diagram at a time.

```pycon
>>> def check(gram, lift):
...     d, term = product_diagram(gram, lift)
...     c, o = d.C, d.O
...     alt = o*(c("A")*c("P","L") + c("P")*c("L") + c("L","P")*c("B"))*o
...     return (term == alt, d.verify_rewrite(term, alt),
...             d.prove_paths(("A","P","L"), ("A","L")).verify(d),
...             d.prove_paths(("P","L","B"), ("P","B")).verify(d),
...             d.maps["P","L"].is_isometric_isomorphism)
>>> g = ((1,1),(1,5))
>>> ranks(cell(1,1,5)), check(g, -1), check(g, 0)
((0, 1, 2), (True, True, True, True, True), (True, True, True, True, False))
>>> check(w.lattice.gram, 0)
(True, True, True, True, False)

```

In the first example the section is canonical. The two lifts of
the quotient unit are $(-1,1)$ and $(0,1)$. Only the first is
orthogonal. In the half-shift plane the marked section is inherited
and the orthogonal lift $(-1/2,1)$ is unavailable integrally.
Graph rewrites and equal actions on the grades cannot certify
transport of cells.

## 9. A separate shell check

For [Li's four-dimensional packing witness](lean-lattice-coverage.md#a-packing-witness-in-four-dimensions)
take the columns $e_1+e_2,e_1+e_3,e_1-e_3,e_2+e_4$. They have the
[star Gram](record-grams.md#a-four-vector-witness) and absolute
determinant two. Their even coordinate sums therefore identify the
entire even-sum lattice. Double the Gram. Squared length at most four
now requires unscaled integral coordinates of squared sum at most
two. Parity excludes one. Apart from zero this gives exactly six
pairs of positions and four sign choices. Compare the actual images
of the Gram shell to these roots.

```pycon
>>> from lattice_filtration_equations.planar_examples import scaled_d4_contacts
>>> roots = scaled_d4_contacts()
>>> len(roots), len(set(roots)), {sum(t*t for t in v) for v in roots}
(24, 24, {2})

```

The output uses unscaled ambient integer coordinates. The physical
contact distance is two. This check says nothing about covering,
quantization, the optimal packing density or its equality cases.

## 10. Evidence and replay

The [annotated primary sources](../neighbors.md#planar-voronoi-cells-and-projected-quotients)
give precedents for the superbase, covering and moment formulas,
classification by conorms and product comparison. In particular
the planar mean agrees with de Jong and Shokrieh's three-edge example.
The inverse calculations, marked gaps, matched examples and filtration
comparisons above are local derivations. No claim of historical priority
is intended. [Matrix Gauss sums](matrix-gauss.md) concern finite
Fourier analysis. The reduction used here is the binary metric
algorithm of the [filtration solver](../src/lattice_filtration_equations/filtration.py).

The [Lean modules](../lean/README.md#ccxviii--planar-voronoi-cells)
prove integer inequalities for all coefficient pairs, cleared
polynomial identities, oriented summation and recovery. Their
arithmetic is independent of the Python implementation. The
passage to real measure, geometric tiling, the flag arguments and
the analytic meaning of the polynomial primitives are written proofs.

The [constructor](../src/lattice_filtration_equations/planar_voronoi.py)
uses §2 and an origin fan. The verifier requires the complete signed
candidate list for the supplied reduced chart even at a rectangle.
It rechecks the typed isometry, solves all bisector pairs, checks
feasibility, cyclic adjacency and incidences, and integrates with
a different fan. Averaging over three edge midpoints integrates
quadratics exactly on a triangle, as substitution on the six
monomials through degree two shows. Verification also compares the
closed scalar formulas. The representation starts at the least vertex
in input coordinates. Exact arithmetic can require large integers.

The [independent reference](../tests/test_planar_reference.py)
uses only the two input basis strips to enclose the true cell.
Take $R_0$ to be the greatest squared norm of their four corners.
Cauchy–Schwarz excludes every cutting or touching vector with
$Q(v)\gt4R_0$. The [dual coordinate bound](theta-cosets.md#exact-enumeration)
then gives $v_i^2\le4R_0(G^{-1})_{ii}$. Enumerate that whole box,
integrate by vertical slices and also integrate polynomials directly
on selected triangles. The [regressions](../tests/test_planar_voronoi.py)
cover invalid metrics, tampering, direct closest-point ties,
independent charts, finite glue, canonical walls and graph controls.
These finite tests are evidence for the implementation.

```bash
python -m lattice_filtration_equations.planar_examples
python -m doctest -v doc/planar-voronoi.md
python -m unittest discover -s tests -p 'test_planar*.py' -v
lake build
lake env leanchecker -v LatticeFiltration.PlanarBisectors LatticeFiltration.PlanarMoments LatticeFiltration.PlanarConorms
```
