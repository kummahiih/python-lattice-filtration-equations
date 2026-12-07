# Worked examples XII: larger semistable quotient blocks

The [binary classification](unequal-family-classification.md) proves
that every positive binary component Gram B has a semistable tensor
$B\otimes H$ exactly when the shortest squared norm m of B satisfies
$m^2\ge\det B$, where $H$ is the A2 Gram of IX. We now use that theorem
as a reusable certificate rather than attempting to split every
canonical quotient into rank-two blocks.

## 51. A collective family with a genuinely rank-four quotient

Use the unimodular row basis $U=(e_1+e_2+e_3,e_2,e_3)$ in component
coordinates. For $p\gt 0$, $a\gt 0$, $D=ac-b^2\gt 0$ and arbitrary real x,y, set

$$
B=\begin{pmatrix}a&b\cr b&c\end{pmatrix},\qquad
T=\begin{pmatrix}1&0&0\cr x&1&0\cr y&0&1\end{pmatrix},
\qquad A=T \mathrm{diag}(p,B) T^T.
$$

Here K is the original scalar Gram, given by $K=U^{-1}AU^{-T}$,
and the rank-six lattice has Gram $K\otimes H$. Positivity follows
from the two invertible congruences and the positive diagonal blocks.
The actual first stage W has basis rows (1,0,1,0,1,0) and
(0,1,0,1,0,1); tensoring U with the identity proves saturation.

Write $z=1-x-y$. In original coordinates the diagonal coefficients
are $pz^2+a+2b+c$, $px^2+a$, $py^2+c$. The doubled cross coefficients
are $2(pzx-a-b)$, $2(pzy-b-c)$, $2(pxy+b)$.
Their sum is $p(z+x+y)^2=p$, so the mixed metric is pH.
This retains the actual cancellation rather than assuming a short vector.

The adapted component Gram is

$$
A=\begin{pmatrix}
p&px&py\cr
px&a+px^2&b+pxy\cr
py&b+pxy&c+py^2
\end{pmatrix}.
$$

Projection away from W subtracts the block with entries
$px^2,pxy,py^2$ from the bottom-right block, leaving exactly B.
In the full tensor metric the quotient is $B\otimes H$ by the
Schur-complement identity of IX. The determinants are
$d_1=3p^2$ and $d_2=9D^2$; the cumulative determinant is
$27p^2D^2$.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.a2_blocks import (
    ...     collective_tail, verify_universal_identities, canonical_ranks, diagram)
    >>> verify_universal_identities()
    True
    >>> f=collective_tail(2,F(13,4),F(5,4),F(13,4),1,-2)
    >>> f.basis[:2]
    ((1, 0, 1, 0, 1, 0), (0, 1, 0, 1, 0, 1))
    >>> [str(q.det_squared) for q in f.quotients]
    ['12', '729']
    >>> [q.rank for q in f.quotients]
    [2, 4]
    >>> f.canonical,canonical_ranks(f)
    (True, (0, 2, 6))

The rank-two quotient pH is always semistable. For the rank-four
quotient the theorem of XI is essential. On the Gauss-reduced chamber
$2\lvert b\rvert\le a\le c$, the minimum m is a, so the tail is
semistable exactly when $a^2\ge D$. Equivalently, on that chamber
$c\le a+b^2/a$. For an arbitrary positive binary B, exact rank-two
reduction decides this condition; no reduced-coordinate assumption
is made by the executable certifier.

The slope inequality for the proposed two-block flag is

$$
\frac{\log(3p^2)}{4}\lt \frac{\log(9D^2)}{8}
\iff p^2\lt D.
$$

Thus on the positive domain the proposed flag is strict canonical
if and only if $m^2\ge D$ and $p^2\lt D$. For $m^2\ge D$ and
$p^2=D$, both semistable blocks have equal slope and the whole
rank-six lattice is semistable by the extension theorem of IX.
No such conclusion is inferred from a failed search. If the tail
is unstable or the slopes decrease, this particular certificate is
inconclusive about the full canonical filtration.

For the rational family above, $D=9$ and $m=13/4$. The tail is
semistable even though B has nonzero off-diagonal entries.
The exact wall is p=3; changing the sign of b or the shear
parameters does not alter these conditions.

    >>> wall=collective_tail(3,F(13,4),F(5,4),F(13,4),1,-2)
    >>> wall.canonical,canonical_ranks(wall)
    (False, (0, 6))
    >>> collective_tail(2,F(13,4),F(-5,4),F(13,4),F(-2,3),F(5,7)).canonical
    True
    >>> canonical_ranks(collective_tail(4,F(13,4),F(5,4),F(13,4),1,-2)) is None
    True
    >>> unstable=collective_tail(F(1,2),4,-8,17,0,0)
    >>> unstable.increasing,unstable.quotients[1].semistable
    (True, False)
    >>> canonical_ranks(unstable) is None
    True
    >>> collective_tail(1,1,2,4,0,0)
    Traceback (most recent call last):
    ...
    ValueError: Require p>0, a>0 and a*c>b*b

## 52. Reusable certificate and graph selection

For a rational positive definite K of any component dimension,
certify_a2_flag accepts a supplied unimodular integral component row
basis and complete component ranks whose increments are one or two.
It independently computes the full lifted projected Gram and the
scalar projected Gram, checks the tensor identity, unimodularity,
and checks the actual determinant against both the tensor determinant
formula and the ratio of cumulative determinants. It decides
semistability for each lifted rank-two or rank-four quotient using
the respective exact theorem. Returned FlagCertificate ranks are
actual lattice ranks, not component ranks.

The existing generic certify_flag remains restricted to rank-one/two
quotients. No arbitrary rank-four metric is accepted under the new
theorem. The canonical_ranks helper merges consecutive ties only
when every block is certified semistable and the slopes are
nondecreasing. This can produce higher-rank semistable blocks by
extension, without claiming a general flag discovery algorithm.

    >>> from lattice_filtration_equations.a2_blocks import certify_a2_flag
    >>> from lattice_filtration_equations.coupled_examples import units
    >>> k=((1,0,0),(0,1,0),(0,0,3))
    >>> canonical_ranks(certify_a2_flag(k,units(3),(0,2,3)))
    (0, 4, 6)
    >>> canonical_ranks(certify_a2_flag(k,units(3),(0,1,2,3)))
    (0, 4, 6)

The graph family $C(Z)*(C(W)+I)*C(L)$ is interpreted as two
candidate paths, not as a lattice sum. Select the strict flag by
subtracting the direct path, or select the merged flag by subtracting
the intermediate path; restore the exposed ports with
C(Z)*O + O*C(L). Geometric certification precedes graph rewriting.

    >>> from lattice_filtration_equations.semantics import context_equal
    >>> e,t=diagram(f)
    >>> print(t)
    C(Z) * C(W) * C(L)
    >>> context_equal(e,t)
    True
    >>> e,t=diagram(wall)
    >>> print(t)
    C(Z) * C(L)
    >>> context_equal(e,t)
    True

Run python -m lattice_filtration_equations.a2_blocks for symbolic
checks, bounded discovery as a negative control and three graph
saturation modes under matched budgets. The earlier discovery
algorithm cannot return the strict rank-six canonical flag with a
rank-four semistable quotient: its supported quotient widths do not
include four. A negative search result is not used as the proof.
There is no speedup claim. Lean checks denominator-cleared
Schur cancellation over integers, not the geometric extension or
rank-four semistability theorem.

**Python example source:** [`a2_blocks.py`](../src/lattice_filtration_equations/a2_blocks.py)
