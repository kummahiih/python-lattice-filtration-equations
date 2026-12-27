# CCXIX — When can a nonsplit canonical flag attain the product covering radius?

[Previous chapter](planar-voronoi.md#7-a-sharp-limitation-in-rank-three) · [Certificate](../src/lattice_filtration_equations/planar_attachment.py) · [Category equations](../src/lattice_filtration_equations/attachment_examples.py) · [Lean scope](../lean/README.md#ccxix--planar-attachments) · [Sources](../neighbors.md#planar-attachments)

Stack triangular lattices two units apart. Move each layer by a third of
one generator and two thirds of the other relative to the preceding layer.
The canonical plane and the projected line stay the same. So does the
worst squared error. Yet this shift gives the **smallest possible mean
squared error** among all shifts at that spacing.

| Shift in the triangular basis | Order | Squared covering radius | Mean squared error |
| --- | ---: | ---: | ---: |
| Zero | 1 | 5/3 | 11/18 |
| Half of the first generator | 2 | 3/2 | 233/384 |
| One third and two thirds | 3 | 5/3 | 131/216 |

The second row minimizes the worst error. The third minimizes the mean.
We first explain the difference for every canonical plane followed by a
line. Section 7 proves both triangular optima on a continuous region.

## 1. The marked extension

Write $A$ for a Euclidean plane lattice, $G$ for its Gram matrix in the
chosen basis, $D=\det G$, and $Q(x)=x^tGx$. In horizontal coordinates
and units of one vertical step the lattice consists of $(n+jt,j)$ with
$n\in\mathbb Z^2$ and $j\in\mathbb Z$. The squared length of $(x,s)$
in these coordinates is $Q(x)+Hs^2$ with $H\gt0$. In the **lattice basis**
the same point has coordinates $(x-st,s)$. The Gram and determinant are

```math
G_L=\begin{pmatrix}G&Gt\cr t^tG&H+Q(t)\end{pmatrix},
\qquad \det G_L=DH.
```

The height map is onto the integers, with saturated kernel $A$.
Its projected Gram is $(H)$ and the unit has unique orthogonal lift
$(-t,1)$ in the lattice basis. Changing the integral lift changes $t$
by a lattice vector. We call its class on the planar torus the attachment.

**Canonical criterion.** The whole canonical filtration is the displayed
flag of ranks $(0,2,3)$ exactly when $A$ is semistable and $H^2\gt D$.
Indeed the squared covolumes raised to the reciprocal grade ranks
are $\sqrt D$ and $H$, and a line is always semistable. Apply the
[semistable quotient criterion](local-degrees.md#5-projected-volume-and-canonical-slopes).
At equality semistable grades [merge](parametric-families.md#the-equality-wall).
A reversed comparison rules out this flag. If the plane is unstable,
it can still occur after an earlier line. In that case insert its own
canonical line first. In the reduced chart below the squared steps
are then $p+r,D/(p+r),H$, so the plane occurs exactly if the last
step strictly exceeds the second. Necessity follows by restricting
the canonical flag at a stage, and sufficiency by the same criterion.

Use the [reduced conorm chart](planar-voronoi.md#1-six-inequalities-including-the-redundant-ones)

```math
G=\begin{pmatrix}p+r&-r\cr-r&q+r\end{pmatrix},\qquad
0\le r\le p\le q,\quad D=pq+pr+qr\gt0.
```

Write $V$ for the closed origin cell and $R,M$ for the plane's squared
covering radius and mean squared error. By CCXVIII,

```math
4R=p+q+r-pqr/D,\qquad 12M=p+q+r+pqr/D.
```

The shortest squared length is $p+r$. Semistability is equivalent
to $(p+r)^2\ge D$, hence $q\le p+r$. Consequently

```math
(p+q+r)^2=4D-4pr+(p+r-q)^2\le4D-3pr.
```

Thus $2R\le\sqrt D$, with equality only for the square, and **$2R\lt H$**
for a proper canonical plane grade. An unequal rectangle fails the
semistability hypothesis. We keep it as a marked comparison case.

## 2. A sharp two-layer test

Let $a(x)$ be the minimum of $Q(x-n)$ over integral $n$, put
$b(x)=a(x-t)$, and define $\Delta=\max_x\lvert a(x)-b(x)\rvert$.
All are continuous torus data. In any horizontal dimension the following
equivalence holds on the **whole closed slab**. The first line is required for every $x$ and $0\le s\le1$.

```math
\begin{aligned}
\min_{j\in\mathbb Z}\bigl(a(x-jt)+H(s-j)^2\bigr)
&=\min\bigl(a(x)+Hs^2,b(x)+H(1-s)^2\bigr)
\cr
&\qquad\Longleftrightarrow\qquad
H\ge\Delta\quad\text{or}\quad 2t\in A.
\end{aligned}
```

Here and below membership in $A$ is read in its lattice coordinates.
For $j=-k$ with $k\ge1$ the horizontal saving over layer zero is at
most $k\Delta$ by telescoping. The vertical cost increases by at least
$Hk^2$. The same comparison with layer one treats $j=1+k$.
If twice the shift is integral, compare the even layers with zero
and the odd layers with one. Their horizontal costs agree within
each parity. In particular $H\ge R$ suffices for every shift,
with strict exclusion of all omitted layers if $H\gt R$.

Conversely, if $H\lt\Delta$, evenness and translation give an open set
where $a(x)\gt a(x+t)+H$. At $(x,0)$ comparison with layer $-1$
forces $a(x-t)\le a(x+t)$. At $(x+t,1)$ comparison with layer 2
forces the reverse inequality. On a smaller open ball both translated
distance functions use fixed nearest sites, since the locally finite
bisector walls have empty interior. Equal quadratics there have the
same center, so $2t\in A$. For a single fixed horizontal point, it
suffices and is necessary to compare all negative layers at zero and
all layers above one at one. Their cost differences against either
kept layer can only increase moving away from that endpoint.
Layers whose vertical cost there exceeds $R$ can be skipped.

In the plane one can obtain the exact threshold from the deep-hole
classes $D_A$ alone. On $V$ the difference $a-b$ is the maximum of
$2\langle x,u\rangle-Q(u)$ over $u\in t+A$. This convex function
takes its maximum at a vertex. Reflection $x\mapsto t-x$ exchanges
the signs. Every planar vertex is deep, giving

```math
\Delta=R-\min_{d\in D_A}a(d-t).
```

## 3. Integrating a vertical fiber

Assume first $H\ge\Delta$. At a fixed horizontal point abbreviate
$d=a-b$. Subtracting the two branches gives $d+2Hs-H$.
The lower layer wins up to $z=(H-d)/(2H)$, which lies in the slab.
Its cost increases up to the crossing, and the upper cost decreases
thereafter. The maximum and the integral over the unit height interval are

```math
\begin{aligned}
a+Hz^2&=\frac H4+\frac{a+b}{2}+\frac{d^2}{4H},\cr
az+b(1-z)+\frac H3\bigl(z^3+(1-z)^3\bigr)
&=\frac{a+b}{2}+\frac H{12}-\frac{d^2}{4H}.
\end{aligned}
```

The prism over $V$ from zero to one is a fundamental region up to
its boundary. First reduce the height, subtract that multiple of
the layer generator, then reduce in the plane. The coordinate volume
is one, and the physical Jacobian $\sqrt{DH}$ cancels in the normalized
mean. The squared distance is periodic. Its maximum on the prism is
the squared covering radius and its mean is the Voronoi mean.
Denote normalized planar Haar integration by $\mathbb E$. Both
horizontal costs have mean $M$. Therefore

```math
\boxed{M_L=M+\frac H{12}-\frac{J(t)}{4H}},\qquad
J(t)=\mathbb E[(a-b)^2]=2\bigl(C(0)-C(t)\bigr),\quad
C(t)=\mathbb E[a(x)a(x-t)].
```

```math
\boxed{R_L=\frac H4+\max_x\left(\frac{a+b}{2}+\frac{(a-b)^2}{4H}\right)}.
```

These formulas hold for every horizontal rank under the same bound.

Semistability alone no longer guarantees the bound. The standard
integer lattice of rank five is semistable by the integral minor
formula for squared covolume. Take $H=6/5$ and all five shift
coordinates equal to $49/100$. The slopes strictly increase, but
at zero the horizontal difference has magnitude $2401/2000\gt H$.
Twice the shift is nonintegral. Thus even a canonical extension
can require more layers in higher rank.

For rank three the [normalized second moment](quantization.md) is
the positive cube root of $(M_L/3)^3/(DH)$. The projected product
has the same squared covolume.

**When clipping matters.** For a half-period with $H\lt\Delta$,
replace $z$ by the nearest point of $[0,1]$. Evaluating the integral
there adds $(\lvert d\rvert-H)_+^2/(4H)$ to the previous fiber mean,
where the positive part is the maximum with zero. Indeed moving a
switch from $z$ to $w$ changes the primitive by $H(w-z)^2$.
For $\lvert d\rvert\gt H$ the maximum is now $\min(a,b)+H$.
On a unit square with shift $(1/2,0)$ and $H=1/8$ the unclipped
calculation would give radius squared $17/32$ and mean $13/96$.
The correct values are $25/64$ and $9/64$.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.transformations import Lattice, prefix_quotient, change_basis
>>> from lattice_filtration_equations.planar_attachment import planar_attachment
>>> square = Lattice("S", ((1,0),(0,1)))
>>> short = planar_attachment(square, (F(1,2),0), F(1,8))
>>> short.crossing_threshold, short.covering_squared, short.mean_squared_error
(Fraction(1, 4), Fraction(25, 64), Fraction(9, 64))
>>> boundary = planar_attachment(square, (F(1,3),0), F(2,9))
>>> boundary.crossing_threshold, boundary.canonical
(Fraction(2, 9), False)
>>> planar_attachment(square, (F(1,3),0), F(1,10))
Traceback (most recent call last):
...
ValueError: An omitted layer wins somewhere on the slab

```

In the last example at $x=(-1/3,0)$ and $s=0$, layer $-1$ costs
$1/10$ against $1/9$ for the best retained layer. The constructor
rejects this geometry. The direct three-dimensional test still works.

## 4. Which equality survives?

The two adjacent layers alone give an upper bound $R+H/4$ at every
point, even below the threshold. On the lower half of the slab use
layer zero, and on the upper half use layer one. Equality requires the
midpoint and **both** horizontal costs equal to $R$. Whenever the
two-layer test holds this is also sufficient. Thus

```math
R_L=R+H/4\quad\Longleftrightarrow\quad [t]\in D_A-D_A.
```

In contrast $J(t)=0$ forces $a=b$ everywhere by continuity. At zero
this says $t\in A$. Clipping preserves strict improvement wherever
$d\ne0$, since the subtracted excess is smaller than $d^2$ there.
Even when more layers intervene, they can only improve on this
clipped two-layer mean.

For the specified flag, the following are therefore equivalent for
**all** positive spacings.

- The attachment vanishes and an orthogonal integral unit lift exists.
- The extension splits as the marked orthogonal product.
- The centered Voronoi cells agree in the common orthogonal ambient space.
- The means agree, equivalently the normalized second moments agree.

Indeed splitting gives the product cell by separation, and cell equality
gives equal means by integration. A rational orthogonal lift alone
always exists. In the strict canonical regime an unmarked isometry
to the product must preserve its canonical plane, hence also forces
splitting. All shifts here have the same graded metrics and canonical
ranks. Even the ranks together with the quotient metric do not recover
the plane, as the square and triangular planes with $H=4$ show.
The ranks alone cannot recover the quotient either, since one can
increase $H$.

**Classifying the exceptions.** A rectangle has one vertex class and
only zero works. For a genuine hexagon put

```math
h=\frac{(q+r)p}{2D},\quad k=\frac{(p+r)q}{2D},\quad
v=(h,-k),\quad w=(-rq/D,rp/D).
```

The [six vertices](planar-voronoi.md#2-facets-vertices-and-area)
give exactly the two classes $\pm v$. Their differences are
$0,\pm 2v$, with $2v\equiv w$. Both positive magnitudes in $w$
are strictly less than $1/2$ because $r\le p\le q$ and $D=pq+pr+qr$.
This gives three distinct differences. For a rational metric their
orders are the least common multiples of the reduced coordinate
denominators. Taking $r=1$ and $p=q=m-2$ realizes every order
$m\ge3$ in a semistable plane with $H=m$. The three classes form a
subgroup exactly at order three. Then both magnitudes must equal
$1/3$, forcing $p=q=r$. For the skew Gram with diagonal entries
$5,11/2$ and mixed entry $-2$ the exceptional order is 47.

```pycon
>>> skew = Lattice("K", ((5,-2),(-2,F(11,2))))
>>> exceptional = planar_attachment(skew, (F(14,47), F(35,47)), 6)
>>> exceptional.canonical, exceptional.order, exceptional.covering_deficit
(True, 47, Fraction(0, 1))
>>> exceptional.mean_deficit > 0
True
>>> rectangular = Lattice("U", ((2,0),(0,3)))
>>> planar_attachment(rectangular, (0,0), 6).canonical
False

```

**A sharper spacing law.** For a nonzero exceptional class, covering
equality actually holds exactly when $H\ge pqr/D$, even where two
layers fail. Take $t=2v$ modulo the plane. The common deep point
must be $v$ modulo the lattice since the two nonzero differences
are distinct. Layers $-1,2$ there have horizontal cost $a(3v)$.
By the threshold formula $\Delta=R-a(3v)$. To compute it, $3v$
is represented by $v+w$. Its doubled dual coordinates are
$(p-r,-q+r)$ since $Gw=(-r,r)$. The three bands place it in $V$.
Subtracting the two squared norms gives $\Delta=2pqr/D$.
At the midpoint the next layers gain vertically $2H$ in cost, so
$2H\ge\Delta$ is necessary. For layers $-j,1+j$ with $j\ge1$ the
vertical increase is $j(j+1)H$ against a saving at most $j\Delta$.
This proves sufficiency. Negate for the other class. In the triangular
case equality starts at $H=1/3$, the global two-layer formula at
$2/3$, and the canonical flag only above $\sqrt3$.

## 5. Exact overlaps and the worked example

For every center $u\in t+A$ take $P_u=V\cap(u+V)$. The cells cover
$V$ and distinct interiors are disjoint by nearest-site uniqueness
away from bisectors. Their intersections with the boundary still
matter for the maximum and for checking completeness.

**Enumeration.** By symmetry and convexity, $P_u$ is nonempty
exactly when $u\in V-V=2V$. Its midpoint $u/2$ is a witness.
In reduced coordinates the largest absolute coordinates on $2V$
are $1+rq/D$ and $1+rp/D$ by the vertex list. Both are less than
two. After reducing the shift modulo one each integer correction
therefore lies between $-2$ and 1 inclusive. Test the six doubled
inequalities. The constructor uses the actual coordinate extrema,
so even a large integral shear does not enlarge this search.
The verifier independently checks the entire sixteen-element box.

**Moments and maxima.** On $P_u$ one has

```math
a=Q(x),\qquad b=Q(x-u),\qquad
d=2x^tGu-Q(u)=2(x-u/2)^tGu.
```

Translate the polygon by $-u/2$ and contract its
[second moment tensor](planar-voronoi.md#3-covering-and-the-second-moment)
with $2Gu$ on both sides. This integrates the square without needing
first moments. For a clipped cap use an origin on the line $d=H$,
namely $(Q(u)+H)u/(2Q(u))$. A nonempty strict cap implies $u\ne0$.
Reflection about the midpoint gives the other cap. The verifier
uses both caps separately. On a triangle of area $B$ with affine
values $e,f,g$ it uses

```math
\int d^2=\frac B6(e^2+f^2+g^2+ef+fg+ge).
```

This follows by integrating the barycentric squares and products,
whose averages are $1/6$ and $1/12$. The covering expression is a
strictly convex quadratic on each polygon, since the two quadratic
parts are positive definite and the affine square is convex.
A nonvertex lies strictly below the larger value at the ends of some
segment. Thus **every** maximizer is a refinement vertex. In the
clipped case first cut at $d=\pm H$. On each outer piece a single
positive definite quadratic plus $H$ remains. The extra vertices
can be essential, as the short square in §3 shows. Even without
clipping, for triangular $A$, $t=(0,1/12)$ and $H=4$ all maximizers
are edge intersections, with squared radius $349/216$.

Clipping retains a vertex on a closed side once and inserts an
intersection only on a strict sign change. Deduplication preserves
cyclic order. A segment or point contributes zero area and moment.
The verifier solves all independent line pairs after tightening
parallel inequalities, checks feasibility and positive cyclic order,
and reconstructs the tight indices on **both** copies of all six
bisectors. An extreme point of a bounded planar intersection has
two independent tight normals, including when its dimension drops.
This also explains why repeated or coinciding constraints cause no
loss. Removing even one point contact invalidates the certificate.

**Back to the triangular stack.** Independently of the layer calculation,
start with the ternary Gram, compute its flag and project.

```pycon
>>> from lattice_filtration_equations.crystal_filtration import canonical_small_filtration
>>> from lattice_filtration_equations.euclidean_minima import closest_point
>>> full = Lattice("L", ((2,-1,0),(-1,2,1),(0,1,F(14,3))))
>>> canonical_small_filtration(full.gram).vertices
(0, 2, 3)
>>> q = prefix_quotient(full, 2, "line")
>>> q.map.target.gram, q.lift
(((Fraction(4, 1),),), ((Fraction(-1, 3),), (Fraction(-2, 3),), (Fraction(1, 1),)))
>>> A = Lattice("A", ((2,-1),(-1,2)))
>>> t = F(1,3), F(2,3)
>>> case = planar_attachment(A, t, 4)
>>> case.lattice == full, case.verify(A, t, 4), case.split
(True, True, False)
>>> case.plane.covering_squared, case.plane.mean_squared_error
(Fraction(2, 3), Fraction(5, 18))
>>> for patch in case.overlaps:
...     print(tuple(int(3*z) for z in patch.center), len(patch.vertices), patch.area, patch.integral_squared)
(-2, -4) 1 0 0
(-2, -1) 4 1/3 2/81
(-2, 2) 1 0 0
(1, -1) 4 1/3 2/81
(1, 2) 4 1/3 2/81
(4, 2) 1 0 0
>>> case.covering_squared, case.mean_squared_error, case.mean_deficit
(Fraction(5, 3), Fraction(131, 216), Fraction(1, 216))
>>> x, y, s = case.witnesses[-1]
>>> x, y, s
(Fraction(2, 3), Fraction(1, 3), Fraction(1, 2))
>>> closest_point(full, (x-s*t[0], y-s*t[1], s)).distance_squared
Fraction(5, 3)
>>> case.normalized_second_moment.radicand == F(131,216)**3 / (27*12)
True

```

For the patch centered at $t$ the vertices in order, multiplied by
three, are $(-1,1),(0,0),(2,1),(1,2)$. The affine values are
$0,-2/3,0,2/3$. Splitting along the zero diagonal gives two triangles
of area $1/6$, hence integral $2/81$. The other two positive-area
patches follow by rotations through 120 degrees. Thus $J=2/27$,
and $11/18-(2/27)/16=131/216$. At $(2/3,1/3)$ the two horizontal
residuals are simultaneous holes. That one coincidence preserves
the maximum. Across the interiors the preferred switching height
varies, saving a positive amount on average.

**Independent three-dimensional verification.** The
[reference test](../tests/test_attachment_reference.py) enumerates
all nonzero vectors of squared norm at most the Gram trace $26/3$.
To justify the cutoff, split an integral vector $z=u+w$ by rounding
each odd coordinate of $z/2$ independently either way with equal
probability to obtain $u$. The mean inner product is

```math
\mathbb E\langle u,w\rangle=
\frac14\left(Q_L(z)-\sum_{i:\ z_i\ \mathrm{odd}}(G_L)_{ii}\right).
```

Above the trace some split has positive pairing. Both squared norms
are smaller and their two inequalities imply the omitted one
strictly. Induct on the cleared integer norm. For the finite set use
$z_i^2\le\mathrm{tr}(G_L)(G_L^{-1})_{ii}$ by dual Cauchy–Schwarz.
This is the [coset enumeration bound](theta-cosets.md#exact-enumeration).

There are 42 candidates. Solving independent triples and checking
all inequalities gives **14 vertices**. Eight have squared norm
$49/36$ and six have $5/3$. The **12 quadrilateral facets** have
neighbor vectors given by both signs of

```math
(1,0,0),\ (0,1,0),\ (1,1,0),\ (0,0,1),\ (0,-1,1),\ (-1,-1,1).
```

Cone each triangulated face to zero. A tetrahedron with nonzero
vertices $u,v,w$ contributes absolute determinant divided by six
to coordinate volume. Its mean squared norm is
$`(Q_L(u)+Q_L(v)+Q_L(w)+Q_L(u+v+w))/20`$
by barycentric integration. The totals are volume one and integral
$131/216$. Omitting any facet changes the vertex set and fails the
volume test. These calculations use no translated-cell formulas.

## 6. Can small deficits locate the attachment?

In the crossing regime write $E_M=M+H/12-M_L$ and
$E_R=R+H/4-R_L$. Choose a shortest representative $w$ of the shift
in $V$, and use the [planar tensor](planar-voronoi.md)
$T=\int_V xx^t dx$ in coordinates of area one. Put
$B(w)=w^tGTGw$. Then

```math
\frac{B(w)}{16H}\le E_M\le\frac{B(w)}H,\qquad
E_M=\frac{B(w)}H+O(\lVert w\rVert^3/H)\quad(w\to0).
```

For the lower bound $(w+V)/2$ is in both $V$ and $w+V$ by convexity
and symmetry. At $(w+y)/2$ the difference is $\langle w,y\rangle$.
The area factor is one quarter. For the upper bound integrate the
directional derivative of $a$ along a segment of displacement $w$.
It is twice the pairing of the nearest residual with $w$ almost
everywhere. The function is Lipschitz, so Cauchy–Schwarz on the unit
parameter interval and translation invariance give $J\le4B(w)$.
For the expansion, outside strips of total area $O(\lVert w\rVert)$
along the finitely many sides we have $d=2\langle x,w\rangle-Q(w)$.
On the strips both the difference and the linear term are uniformly
$O(\lVert w\rVert)$. Squaring and integrating gives the stated remainder.
The tensor is positive definite, so the mean detects distance to
splitting at quadratic order.

Let $\ell$ be the shortest distance between distinct vertices of $V$,
and $\delta$ the torus distance from the shift to $D_A-D_A$. Then

```math
\frac{\ell}{8}\delta\le E_R\le\sqrt R \delta.
```

For $x=\sum_i\lambda_i v_i$ a convex combination of vertices,
the distance to the hole classes is at most the weighted mean of
$\lVert x-v_i\rVert$, hence at most the weighted pairwise distance.
Multiplying by $\ell$ bounds this by the weighted pairwise squared
distance $2(R-Q(x))$, by expansion. Apply this to both residuals.
Their distances to holes sum to at least $\delta$. Since
$d^2/H\le\lvert d\rvert\le (R-a)+(R-b)$, the pointwise deficit in
§3 is at least one quarter of that sum of squared-error gaps.
For the upper bound choose the first hole of a nearest difference.
The second residual lies within $\delta$ of its corresponding hole.
Squared distance is $2\sqrt R$-Lipschitz by the ordinary distance
inequality, which proves the bound. Covering therefore measures
distance to a finite set at linear order. It cannot isolate zero.

**Dependence on the parameters.** With fixed metric, restrict the
shift to a bounded parallelogram. Only finitely many translates can
enter. The supporting lines have fixed normals and affine offsets,
so every independent pair gives an affine candidate. Feasibility
and equality give a finite arrangement of linear walls. On each
open region with fixed incidence, triangle determinants have degree
at most two and the affine difference evaluated at vertices has
degree at most two in the shift. Thus $J$ is piecewise polynomial
of degree at most six. For fixed $H\ge R$ the covering value is
the upper envelope of finitely many polynomials of degree at most
four on each region. Further switch sets can be curved. Continuity
extends the values to the walls. Under small metric changes in the
positive definite cone one can instead work on a fixed coordinate
unit square. A uniform lower eigenvalue bound and a uniform bound
from rounding leave finitely many sites. Their costs vary uniformly,
so both errors are continuous, even at facet changes. Within fixed
incidences the vertex formulas are rational in the metric entries.
Uniform scaling of $G,H$ scales both errors by the same factor and
preserves the flag, witnesses and normalized moment.

## 7. Extremal translations

**Rectangles.** For diagonal entries $g_i$ take the fractional
coordinates $z_i$ of the shift and set $u_i=g_i z_i(1-z_i)$ and
$S=u_1+u_2$. With $H\ge R$,

```math
\Delta=S,\qquad E_M=\frac{u_1^2+u_2^2}{12H},\qquad
E_R=\frac S2-\frac{S^2}{4H}.
```

On each circle the squared-distance difference runs linearly between
$-u_i$ and $u_i$ on each of the two arcs between old and new endpoints
of the cell. Its average is zero and its mean square is $u_i^2/3$,
also true for a zero shift. Independence gives the mean formula.
At every refinement vertex the sum of the two costs is $2R-S$.
The absolute difference is at most $S$, attained at an old corner.
Both deficits are maximized exactly at the simultaneous half shift,
since the last expression increases strictly up to $S=H$.

**Triangular plane.** Fix the Gram from §5 and any $H\gt\sqrt3$.
The exact extremes over all real shifts are

```math
\begin{aligned}
\min_t R_L &= H/4+1/2
&&\text{at the three nonzero half periods},\cr
\min_t M_L &= 5/18+H/12-1/(54H)
&&\text{at the two deep-hole classes}.
\end{aligned}
```

Here is a finite polynomial proof. Reduce the shift into the regular
hexagon $V$. Its symmetries permute the twelve triangles obtained
by joining the center to each vertex and each side midpoint.
Use barycentric weights $a,b,c\ge0$ summing to one on the triangle
with vertices $0,(1/2,0),(1/3,-1/3)$ respectively. In this section
these letters denote weights. Thus $t=(b/2+c/3,-c/3)$.

The point $x=(2a+3b+4c,4a+3b+2c)/6$ lies on the side $x_1+x_2=1$
of $V$, and $x-t$ lies on the side $-y_1+2y_2=1$ of $V$.
Check the other inequalities at the three parameter corners, then
interpolate. Both squared costs are at least $1/2$, the squared
distance of each side from zero. The second residual is the midpoint
of that side only when $a+c=0$. Hence only the half shift can attain
the lower bound for covering. There the vertex cost pairs, up to
exchange, are $(1/2,1/2)$ and $(1/6,2/3)$. The second gives
$5/12+1/(16H)\lt1/2$ after subtracting $H/4$.

For a reproducible derivation of the pairs and the mean, label the
six inequalities by 0 through 5, with right side one and normals

```math
(2,-1),\ (1,1),\ (-1,2),\ (-2,1),\ (-1,-1),\ (1,-2).
```

Add six to a label for its translate by $u=t+n$. Each entry below
is a pair of line labels defining one vertex, in cyclic order.

| Integer correction | Pairs |
| --- | --- |
| (−1,−1) | (4,8) (4,5) (5,7) (7,8) |
| (−1,0) | (3,4) (4,11) (6,11) (6,7) (2,7) (2,3) |
| (0,0) | (9,10) (5,10) (0,5) (0,1) (1,8) (8,9) |
| (0,1) | (2,10) (10,11) (1,11) (1,2) |

For a normal $m$ the translated right side is $1+m^tu$.
Solve each pair. The twelve slacks at each listed vertex are
nonnegative at the three corners, hence throughout. For each
successive edge all listed points lie on its left or on the line.
One direct check is to replace every constant one in the right
sides by $a+b+c$, including the multiplier of $n$ in $u$.
All the directed edge determinants against all other points then
have nonnegative coefficients. The four signed polygon areas sum
to $(a+b+c)^2$ in these homogeneous coordinates. Thus the cycles
lie in their respective overlaps and exhaust the area. In the
interior distinct overlaps have disjoint interiors, and a missing
open part would have positive area. Boundary degeneracies follow
by continuity. The table suffices for integration and extrema.
Additional point or segment contacts are retained by §5.

On each edge subtract $u/2$ from the endpoints to obtain $y,z$.
Set $e=2y^tGu$ and $f=2z^tGu$. The contribution from the center
triangle is $\det(y,z)(e^2+ef+f^2)/12$. Summing the twenty terms
and collecting with $a+b+c=1$ gives

```math
\begin{aligned}
16-216J(t)={}&16a^4+64a^3(b+c)+a^2(36b^2+72bc+16c^2)\cr
&+4ab(b+c)(b+2c)+b^2(b+2c)^2.
\end{aligned}
```

The [symbolic check](../tests/test_attachment_extrema.py) verifies
the slacks, determinants, total area and this identity by exact
expansion. The right side vanishes exactly for $a=b=0$.
This proves the mean minimum and its equality cases. In particular
the nonzero covering-equality shifts **maximize the saving in mean**.
Order alone misses this distinction. The order-three shift $(1/3,0)$
at $H=4$ instead gives squared radius $41/27$ and mean $443/729$.

## 8. Integral maps and category equations

Let $m$ be the order of the attachment. The full vertical section
is generated by $(-mt,m)$ in the lattice basis. Its sum with the
horizontal section has index $m$ in $L$, so the square of its
covolume is $m^2DH$ by [CCXV](full-sections.md). Equivalently,
starting from this orthogonal sum, the embedded cyclic glue is
generated by $(mt,1)$ modulo $m$ in its own basis. The split and
shifted lattices intersect in this common sum, of index $m$ in
each, when compared in the orthogonal ambient space. A proper
inclusion between full lattices with identical graded metrics
would contradict equal covolumes. Equal-index enlargements allow
the comparison without that contradiction.

The first diagram compares the plane A, product P, extension L and
quotient B. C is a second copy of the quotient for incoming sections.
N represents its subgroup of multiples of $m$. The edge from N to L
is an orthogonal integral embedding. On C the chosen integral section
may have horizontal correction. Multiplying it by $m$ gives the sum
of that embedding and the inclusion of the cleared correction.

```pycon
>>> from lattice_filtration_equations.attachment_examples import lift_diagram, extension_diagram
>>> d, term = lift_diagram(case)
>>> d.check_commutes(term), d.maps["P","L"].is_isometric_isomorphism
(True, False)
>>> tuple(int(row[0]) for row in d.maps["N","L"].matrix)
(-1, -2, 3)
>>> d.prove_paths(("N","L","B"), ("N","B")).verify(d)
True
>>> integral = planar_attachment(A, (1,-2), 4)
>>> good, left = lift_diagram(integral, (-1,2))
>>> bad, right = lift_diagram(integral)
>>> def edges(term):
...     return sorted((e.source, e.sink) for e in term.operations)
>>> edges(left) == edges(right), good.maps["C","L"] == bad.maps["C","L"]
(True, False)
>>> good.maps["P","L"].is_isometric_isomorphism, bad.maps["P","L"].is_isometric_isomorphism
(True, False)

```

The terms belong to distinct diagram connectors. The code checks
a graph rewrite within each diagram and checks the actual matrices
along competing paths. Even a commuting assignment with the same
grade actions need not preserve distances.

For a plane isometry $U$ and quotient sign $\epsilon$ at fixed $H$,
the only possible filtered isometry has block matrix

```math
\begin{pmatrix}U&Ut-\epsilon t'\cr 0&\epsilon\end{pmatrix}.
```

Orthogonality forces the map on the perpendicular line, hence
this matrix by conversion to lattice coordinates. Conversely it
preserves the form and is unimodular exactly when the last column
is integral, equivalently $Ut\equiv\epsilon t'$ in the target plane.
This is the cyclic case of [CCXVI](glue-extension.md). The refinement
transports by $(x,u)\mapsto(Ux,Uu)$ for positive sign. For negative
sign use $(U(x-u),-Uu)$ and replace $s$ by $1-s$, exchanging layers
and negating the affine difference. Incidences of actual facets are
intrinsic. Redundant rectangle diagonals can change with reduction.

```pycon
>>> swap = change_basis(A, ((0,1),(1,0)), "X")
>>> other = planar_attachment(swap.source, t, 4)
>>> moved = other.transport(swap)
>>> moved.verify(A, t[::-1], 4), moved.transport(swap.inverse()) == other
(True, True)
>>> d, term = extension_diagram(other, case, swap, -1)
>>> tuple(tuple(map(int,row)) for row in d.maps["L","L1"].matrix)
((0, 1, 1), (1, 0, 1), (0, 0, -1))
>>> extension_diagram(other, case, swap, 1)
Traceback (most recent call last):
...
ValueError: Grade isometries do not match the attachment classes

```

## 9. Evidence and next question

The [primary sources](../neighbors.md#planar-attachments) supply
the filtration criterion, product comparison, planar geometry,
glue and moment precedents. The layer tests, deficit bounds and
extremal arguments here are local derivations. No historical priority
is claimed. The [Lean modules](../lean/README.md#ccxix--planar-attachments)
prove cleared inequalities, finite identities and triangular
witnesses. The real integration, tiling, continuity, full
classification and optimization arguments are written mathematics.
The Python implementation is independent. It accepts a typed
rational plane, a pair of integers or fractions and positive exact
squared spacing. The flag test is separate from the slab test.

The [regressions](../tests/test_attachment.py) check thresholds,
tensor bounds, transports and tampering. The [diagram tests](../tests/test_attachment_examples.py)
include a noncommuting assignment with the same graph.
The [3D reference](../tests/test_attachment_reference.py) also
integrates the difference polynomial on planar triangles directly,
using $i!j!/(i+j+2)!$ for the standard triangle monomial of powers
$i,j$. It checks clipping by a separate one-dimensional primitive.

```bash
python -m lattice_filtration_equations.attachment_examples
python -m doctest -v doc/planar-attachment.md
python -m unittest discover -s tests -p 'test_attachment*.py' -v
lake build
lake env leanchecker -v LatticeFiltration.LayerCrossing LatticeFiltration.AttachmentMoments
```

**[Next geometry question](continuation-prompt.md#extremal-attachments)**

Which semistable planes have a shift simultaneously minimizing both
errors? The square has one and the triangular plane has none. Locate
the transition while preserving the canonical grades.
