import LatticeFiltration.NeuralPruning

/-!
Theorem 2 of Chapter CCXXVIII, the optimization on a pair of test vectors.
Work over an ordered field with no analytic library. After rescaling the
metric its restriction to the two vectors lies between their ordinary
Gram matrix and K times that matrix. We use both two-by-two determinant
inequalities directly, avoiding a choice of eigenvectors or square roots.

Here c is the squared norm in the common channels, u = w + (1-w)c
and w = h/g. The chapter supplies the reduction from deletion losses
to this pair of tests. Attainment here concerns the optimal pair of
Gram matrices. The limiting construction of layers with the specified
canonical flags is separate.
-/
namespace LatticeFiltration.NeuralGap
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Comparison of [[a,b],[b,d]] with [[1,c],[c,u]] in quadratic form
order. These are precisely the diagonal and determinant tests on the
two differences. -/
structure Metric (K c u a b d : R) : Prop where
  lower₁ : 1 ≤ a
  lower₂ : u ≤ d
  lowerDet : (b-c)^2 ≤ (a-1)*(d-u)
  upper₁ : a ≤ K
  upper₂ : d ≤ K*u
  upperDet : (K*c-b)^2 ≤ (K-a)*(K*u-d)

private theorem mixed_nonneg {A B C D s t : R}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : s^2 ≤ A*C) (ht : t^2 ≤ B*D) :
    0 ≤ A*D+B*C-2*s*t ∧ 0 ≤ A*C*B*D-s^2*t^2 := by
  have p := OrderedRing.mul_nonneg hA hD
  have q := OrderedRing.mul_nonneg hB hC
  have e := OrderedRing.mul_le_mul_of_nonneg_right hs
    (show 0 ≤ t^2 from OrderedRing.sq_nonneg)
  have f := OrderedRing.mul_le_mul_of_nonneg_left ht (OrderedRing.mul_nonneg hA hC)
  have sq : 0 ≤ (A*D-B*C)^2 := OrderedRing.sq_nonneg
  have aux : (2*s*t)^2 ≤ (A*D+B*C)^2 := by grind
  have gap : 0 ≤ A*D+B*C-2*s*t := by
    by_cases h : A*D+B*C < 2*s*t
    · have hp := OrderedRing.mul_pos (show 0 < 2*s*t-(A*D+B*C) by grind)
        (show 0 < 2*s*t+(A*D+B*C) by grind)
      grind
    · grind
  exact ⟨gap, by grind⟩

/-- A determinant comparison for the sum and the weighted sum of two
positive semidefinite forms. The mixed term and both determinant
remainders have nonnegative coefficients. -/
private theorem mix (K A B C D s t : R) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : s^2 ≤ A*C) (ht : t^2 ≤ B*D) :
    K*(A*D-B*C)^2 ≤
      (K*A+B)*(K*C+D)*((A+B)*(C+D)-(s+t)^2) := by
  obtain ⟨m,n⟩ := mixed_nonneg hA hB hC hD hs ht
  have p := OrderedRing.mul_nonneg (show 0 ≤ K^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ A*C-s^2 by grind)
  have q : 0 ≤ (K*s-t)^2 := OrderedRing.sq_nonneg
  have r := OrderedRing.mul_nonneg m
    (show 0 ≤ (K*s-t)^2 + K^2*(A*C-s^2) + (B*D-t^2) by grind)
  have x := OrderedRing.mul_nonneg hK hA
  have y := OrderedRing.mul_nonneg hK hC
  have z := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (show 0 ≤ K*A+B by grind) (show 0 ≤ K*C+D by grind))
    (show 0 ≤ A*C-s^2 + (B*D-t^2) by grind)
  have k := OrderedRing.mul_nonneg hK n
  grind

/-- Squared angular inequality. The metric comparison alone suffices.
No inequality for the ratio is assumed. -/
theorem angular {K c u a b d r : R} (hK : 1 ≤ K)
    (M : Metric K c u a b d) (ratio : d = r*a) :
    K*(r-u)^2 ≤ (K-1)^2*r*(u-c^2) := by
  obtain ⟨p,q,s,x,y,t⟩ := M
  by_cases eq : K = 1
  · subst K
    have e : d = u := by grind
    have e' : a = 1 := by grind
    subst a d
    have f : r = u := by grind
    subst r
    grind
  have aux := mix K (a-1) (K-a) (d-u) (K*u-d) (b-c) (K*c-b)
    (by grind) (by grind) (by grind) (by grind) (by grind) s t
  have pos := OrderedRing.mul_pos
    (OrderedRing.sq_pos (show K-1 ≠ 0 by grind))
    (OrderedRing.sq_pos (show a ≠ 0 by grind))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
  subst d
  grind

private theorem psd_iff (A B D : R) :
    (∀ x y : R, 0 ≤ A*x^2 + 2*B*x*y + D*y^2) ↔
      0 ≤ A ∧ 0 ≤ D ∧ B^2 ≤ A*D := by
  constructor
  · intro test
    have ax := test 1 0
    have dy := test 0 1
    refine ⟨by grind, by grind, ?_⟩
    by_cases pa : 0 < A
    · have h := test (-B) A
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pa).mp
      grind
    by_cases pd : 0 < D
    · have h := test D (-B)
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pd).mp
      grind
    have v := test 1 1
    have w := test 1 (-1)
    have h : B = 0 := by grind
    have a : A = 0 := by grind
    subst B A
    grind
  · rintro ⟨ha,hd,det⟩ x y
    by_cases pa : 0 < A
    · have sq : 0 ≤ (A*x+B*y)^2 := OrderedRing.sq_nonneg
      have := OrderedRing.mul_nonneg (show 0 ≤ A*D-B^2 by grind)
        (show 0 ≤ y^2 from OrderedRing.sq_nonneg)
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pa).mp
      grind
    have a : A = 0 := by grind
    subst A
    have b : B = 0 := by
      by_cases bz : B = 0
      · exact bz
      · have := OrderedRing.sq_pos bz
        grind
    subst B
    have := OrderedRing.mul_nonneg hd (show 0 ≤ y^2 from OrderedRing.sq_nonneg)
    grind

/-- It suffices to compare quadratic forms on linear combinations of
the two tests. Conversely the determinant conditions entail all these
comparisons, even for dependent tests. -/
theorem metric_iff {K c u a b d : R} :
    Metric K c u a b d ↔ ∀ x y : R,
      x^2 + 2*c*x*y + u*y^2 ≤ a*x^2 + 2*b*x*y + d*y^2 ∧
      a*x^2 + 2*b*x*y + d*y^2 ≤ K*(x^2 + 2*c*x*y + u*y^2) := by
  constructor
  · rintro ⟨l,m,n,p,q,r⟩ x y
    have lo := (psd_iff (a-1) (b-c) (d-u)).mpr ⟨by grind,by grind,n⟩ x y
    have hi := (psd_iff (K-a) (K*c-b) (K*u-d)).mpr ⟨by grind,by grind,r⟩ x y
    grind
  · intro bound
    obtain ⟨l,m,n⟩ := (psd_iff (a-1) (b-c) (d-u)).mp (by
      intro x y
      have := (bound x y).1
      grind)
    obtain ⟨p,q,r⟩ := (psd_iff (K-a) (K*c-b) (K*u-d)).mp (by
      intro x y
      have := (bound x y).2
      grind)
    exact ⟨by grind,by grind,n,by grind,by grind,r⟩

/-- The non-common fraction of the first vector has squared norm 1-c.
The second vector replaces it by a piece of squared norm w*(1-c). -/
def normSq (w c : R) := w+(1-w)*c

/-- Attainable ratios of metric squared norms in the two-test problem. -/
def Attainable (K w r : R) : Prop :=
  ∃ c a b d : R, 0 ≤ c ∧ c ≤ 1 ∧ Metric K c (normSq w c) a b d ∧ d = r*a

/-- Root-free description of the two branches. The second branch
selects the root at least one. See also `radical_value` below. -/
def GapValue (K h w m : R) : Prop :=
  (1 ≤ w ∧ m = K*w) ∨ (w ≤ 1 ∧ 1 ≤ m ∧ (m+w)^2 = h*m*(1+w)^2)

private theorem norm_le_one {w c : R} (hw : w ≤ 1) (hc : c ≤ 1) :
    normSq w c ≤ 1 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ 1-c by grind)
  unfold normSq
  grind

private theorem scale_bound {K r u c : R} (hK : 1 ≤ K) (hr : 0 ≤ r)
    (ang : K*(r-u)^2 ≤ (K-1)^2*r*(u-c^2)) : r ≤ K*u := by
  by_cases hu : u < 0
  · have x := OrderedRing.mul_nonneg (show 0 ≤ (K-1)^2 from OrderedRing.sq_nonneg) hr
    have y := OrderedRing.mul_nonneg x
      (show 0 ≤ c^2-u by have : 0 ≤ c^2 := OrderedRing.sq_nonneg; grind)
    have z := OrderedRing.mul_pos (show 0 < K by grind)
      (OrderedRing.sq_pos (show r-u ≠ 0 by grind))
    grind
  have x := OrderedRing.mul_nonneg (show 0 ≤ K-1 by grind) (show 0 ≤ u by grind)
  have y := OrderedRing.mul_nonneg (show 0 ≤ K-1 by grind) hr
  have z := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ (K-1)^2 from OrderedRing.sq_nonneg) hr)
    (show 0 ≤ c^2 from OrderedRing.sq_nonneg)
  by_cases t : K*u < r
  · have := OrderedRing.mul_pos (show 0 < r-K*u by grind) (show 0 < K*r-u by grind)
    grind
  · grind

private theorem angle_iff {K h r u c : R} (hK : 1 ≤ K) (E : 4*K*h = (K+1)^2) :
    K*(r-u)^2 ≤ (K-1)^2*r*(u-c^2) ↔
      (r-u)^2 ≤ 4*(h-1)*r*(u-c^2) := by
  have e : (K-1)^2 = K*(4*(h-1)) := by grind
  rw [e, Semiring.mul_assoc K, Semiring.mul_assoc K]
  exact Field.IsOrdered.mul_le_mul_iff_of_pos_left (by grind)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Completing the square in the overlap c leaves the polynomial
that determines the second branch of the gap formula. -/
private theorem complete (h w r c : R) :
    ((1-w)^2 + 4*(h-1)*r) *
      ((r-normSq w c)^2 - 4*(h-1)*r*(normSq w c-c^2)) =
    (((1-w)^2+4*(h-1)*r)*c - (1-w)*(r-w+2*(h-1)*r))^2 +
      4*(h-1)*r*((r+w)^2-h*r*(1+w)^2) := by
  unfold normSq
  grind

private theorem above_root {w h m r : R} (hw : 0 < w) (hw' : w ≤ 1)
    (hm : 1 ≤ m) (root : (m+w)^2 = h*m*(1+w)^2) (hr : m < r) :
    0 < (r+w)^2-h*r*(1+w)^2 := by
  have x := OrderedRing.mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ 1+w by grind)
  have y := OrderedRing.mul_nonneg (show 0 ≤ m-1 by grind) (show 0 ≤ r by grind)
  have z := OrderedRing.mul_pos (show 0 < r-m by grind) (show 0 < m*r-w^2 by grind)
  have e : m*((r+w)^2-h*r*(1+w)^2) =
      (r-m)*(m*r-w^2)+r*((m+w)^2-h*m*(1+w)^2) := by grind
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < m by grind)).mp
  rw [e, root]
  grind

/-- Upper bound for the exact two-test problem, including the boundary
K=1 and either choice of branch at w=1. -/
theorem gap_upper {K h w m r : R} (hK : 1 ≤ K) (hw : 0 < w)
    (E : 4*K*h = (K+1)^2) (value : GapValue K h w m)
    (att : Attainable K w r) : r ≤ m := by
  obtain ⟨c,a,b,d,hc,hc',M,ratio⟩ := att
  have ang := angular hK M ratio
  rcases value with ⟨large,eq⟩ | ⟨small,hm,root⟩
  · subst m
    by_cases hr : 0 ≤ r
    · have bound := scale_bound hK hr ang
      have x := OrderedRing.mul_nonneg (show 0 ≤ w-1 by grind) hc
      have y := OrderedRing.mul_le_mul_of_nonneg_left
        (show normSq w c ≤ w by unfold normSq; grind) (show 0 ≤ K by grind)
      grind
    · have := OrderedRing.mul_pos (show 0 < K by grind) hw
      grind
  · by_cases order : m < r
    · have high := above_root hw small hm root order
      by_cases one : K = 1
      · have bound := scale_bound hK (show 0 ≤ r by grind) ang
        have := norm_le_one small hc'
        rw [one] at bound
        grind
      have pos := OrderedRing.sq_pos (show K-1 ≠ 0 by grind)
      have hpos : 0 < 4*(h-1) := by
        apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < K by grind)).mp
        rw [Semiring.mul_zero, show K*(4*(h-1)) = (K-1)^2 by grind]
        exact pos
      have t := OrderedRing.mul_pos hpos (show 0 < r by grind)
      have sq : 0 ≤ (1-w)^2 := OrderedRing.sq_nonneg
      have q := (angle_iff hK E).mp ang
      have lhs := OrderedRing.mul_le_mul_of_nonneg_left q
        (show 0 ≤ (1-w)^2 + 4*(h-1)*r by grind)
      have rhs := OrderedRing.mul_pos t high
      have rem : 0 ≤ (((1-w)^2+4*(h-1)*r)*c -
          (1-w)*(r-w+2*(h-1)*r))^2 := OrderedRing.sq_nonneg
      have diff := complete h w r c
      grind
    · grind

/-- The angular equality can always be realized by a pair of forms at
the upper ratio. Both determinant constraints hold with equality. -/
theorem metric_of_equality {K r u c : R}
    (hK : 1 ≤ K) (hr : 0 < r) (hu : u ≤ r)
    (ang : K*(r-u)^2 = (K-1)^2*r*(u-c^2)) :
    ∃ a b : R, Metric K c u a b (r*a) := by
  have high := scale_bound hK (show 0 ≤ r by grind) (c := c) (by rw [ang]; grind)
  have low := OrderedRing.mul_nonneg (show 0 ≤ K-1 by grind) (show 0 ≤ r by grind)
  have p : 0 < K+1 := by grind
  have q := OrderedRing.mul_pos p hr
  let a := K*(r+u)/((K+1)*r)
  let b := 2*K*c/(K+1)
  have ae : a*((K+1)*r) = K*(r+u) := Field.div_mul_cancel (by grind)
  have be : b*(K+1) = 2*K*c := Field.div_mul_cancel (by grind)
  have e₁ : (a-1)*((K+1)*r) = K*u-r := by grind
  have e₂ : (r*a-u)*(K+1) = K*r-u := by grind
  have e₃ : (K-a)*((K+1)*r) = K*(K*r-u) := by grind
  have e₄ : (K*u-r*a)*(K+1) = K*(K*u-r) := by grind
  have f₁ : (b-c)*(K+1) = (K-1)*c := by grind
  have f₂ : (K*c-b)*(K+1) = K*((K-1)*c) := by grind
  have eq : (K*u-r)*(K*r-u) = ((K-1)*c)^2*r := by grind
  have g : 0 ≤ K*(K*r-u) := OrderedRing.mul_nonneg (by grind) (by grind)
  have j : 0 ≤ K*(K*u-r) := OrderedRing.mul_nonneg (by grind) (by grind)
  have denom := OrderedRing.mul_pos q p
  refine ⟨a,b,?_⟩
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right q).mp
    rw [ae]
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
    have e : r*a*(K+1) = K*(r+u) := by grind
    rw [e]
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right denom).mp
    rw [show (b-c)^2*((K+1)*r*(K+1)) = ((b-c)*(K+1))^2*r by grind,
        show (a-1)*(r*a-u)*((K+1)*r*(K+1)) =
          ((a-1)*((K+1)*r))*((r*a-u)*(K+1)) by grind, f₁, e₁, e₂, eq]
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right q).mp
    rw [ae]
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
    have e : r*a*(K+1) = K*(r+u) := by grind
    rw [e]
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right denom).mp
    rw [show (K*c-b)^2*((K+1)*r*(K+1)) = ((K*c-b)*(K+1))^2*r by grind,
        show (K-a)*(K*u-r*a)*((K+1)*r*(K+1)) =
          ((K-a)*((K+1)*r))*((K*u-r*a)*(K+1)) by grind, f₂, e₃, e₄,
        show K*(K*r-u)*(K*(K*u-r)) = K^2*((K*u-r)*(K*r-u)) by grind, eq]
    grind

/-- Explicit maximizing overlap on the curved branch. For m > 1 it
can be written as (1-w)(m+w)/(2m-1-w²), with no choice of radicals. -/
theorem optimal_overlap {K h w m : R} (hw : 0 < w)
    (E : 4*K*h = (K+1)^2) (small : w ≤ 1) (hm : 1 ≤ m)
    (root : (m+w)^2 = h*m*(1+w)^2) :
    ∃ c : R, 0 ≤ c ∧ c ≤ 1 ∧
      K*(m-normSq w c)^2 = (K-1)^2*m*(normSq w c-c^2) := by
  by_cases one : m = 1
  · subst m
    refine ⟨1,by grind,by grind,?_⟩
    unfold normSq
    grind
  have x := OrderedRing.mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ 1+w by grind)
  have pd : 0 < 2*m-1-w^2 := by grind
  have pn := OrderedRing.mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ m+w by grind)
  have diff := OrderedRing.mul_pos (show 0 < 1+w by grind) (show 0 < m-1 by grind)
  let c := (1-w)*(m+w)/(2*m-1-w^2)
  have ce : c*(2*m-1-w^2) = (1-w)*(m+w) := Field.div_mul_cancel (by grind)
  have lo : 0 ≤ c := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pd).mp
    rw [ce, Semiring.zero_mul]
    exact pn
  have hi : c ≤ 1 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pd).mp
    rw [ce]
    grind
  refine ⟨c,lo,hi,?_⟩
  have den : ((1-w)^2+4*(h-1)*m)*(1+w)^2 = (2*m-1-w^2)^2 := by grind
  have num : ((1-w)*(m-w+2*(h-1)*m))*(1+w)^2 =
      (1-w)*(m+w)*(2*m-1-w^2) := by grind
  have nz : (1-w)^2+4*(h-1)*m ≠ 0 := by
    intro e
    rw [e, Semiring.zero_mul] at den
    have := OrderedRing.sq_pos (show 2*m-1-w^2 ≠ 0 by grind)
    grind
  have opt : ((1-w)^2+4*(h-1)*m)*c = (1-w)*(m-w+2*(h-1)*m) := by
    have zero : (((1-w)^2+4*(h-1)*m)*c - (1-w)*(m-w+2*(h-1)*m))*(1+w)^2 = 0 := by
      rw [show ∀ x y z : R, (x-y)*z = x*z-y*z by intros; grind, num,
        show ((1-w)^2+4*(h-1)*m)*c*(1+w)^2 =
          (((1-w)^2+4*(h-1)*m)*(1+w)^2)*c by grind, den,
        show (2*m-1-w^2)^2*c = c*(2*m-1-w^2)*(2*m-1-w^2) by grind, ce]
      grind
    have := OrderedRing.sq_pos (show 1+w ≠ 0 by grind)
    exact AddCommGroup.sub_eq_zero_iff.mp
      ((Field.of_mul_eq_zero zero).resolve_right (by grind))
  have rem := complete h w m c
  rw [opt, root] at rem
  have eq : ((1-w)^2+4*(h-1)*m) *
      ((m-normSq w c)^2-4*(h-1)*m*(normSq w c-c^2)) = 0 := by rw [rem]; grind
  have clear := AddCommGroup.sub_eq_zero_iff.mp ((Field.of_mul_eq_zero eq).resolve_left nz)
  rw [clear, show (K-1)^2 = K*(4*(h-1)) by grind]
  grind

/-- Attainment of both pieces, including the disjoint case c=0. -/
theorem gap_attained {K h w m : R} (hK : 1 ≤ K) (hw : 0 < w)
    (E : 4*K*h = (K+1)^2) (value : GapValue K h w m) : Attainable K w m := by
  rcases value with ⟨large,eq⟩ | ⟨small,hm,root⟩
  · subst m
    have x := OrderedRing.mul_nonneg (show 0 ≤ K-1 by grind) (show 0 ≤ w by grind)
    refine ⟨0,1,0,K*w,by grind,by grind,?_,by grind⟩
    unfold normSq
    constructor <;> grind
  · obtain ⟨c,lo,hi,e⟩ := optimal_overlap hw E small hm root
    have u := norm_le_one small hi
    obtain ⟨a,b,M⟩ := metric_of_equality hK (show 0 < m by grind) (by grind) e
    exact ⟨c,a,b,m*a,lo,hi,M,rfl⟩

/-- The gap value is the maximum over comparable two-test metrics. -/
theorem gap_optimal {K h w m : R} (hK : 1 ≤ K) (hw : 0 < w)
    (E : 4*K*h = (K+1)^2) (value : GapValue K h w m) :
    Attainable K w m ∧ ∀ r, Attainable K w r → r ≤ m :=
  ⟨gap_attained hK hw E value, fun _ => gap_upper hK hw E value⟩

private theorem one_le_h {K h : R} (hK : 1 ≤ K) (E : 4*K*h = (K+1)^2) :
    1 ≤ h := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 4*K by grind)).mp
  rw [E]
  have sq : 0 ≤ (K-1)^2 := OrderedRing.sq_nonneg
  grind

/-- Identify the larger root using two nonnegative square roots supplied
by the caller. Their existence is not required of an ordered field. -/
theorem radical_value {K h w s t : R} (hK : 1 ≤ K) (hw : 0 < w)
    (E : 4*K*h = (K+1)^2) (small : w ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (S : s^2 = h) (T : t^2 = h*(1+w)^2-4*w) :
    GapValue K h w (((s*(1+w)+t)/2)^2) := by
  have hh := one_le_h hK E
  have s1 : 1 ≤ s := by
    by_cases low : s < 1
    · have := OrderedRing.mul_pos (show 0 < 1-s by grind) (show 0 < 1+s by grind)
      grind
    · grind
  have t1 : 1-w ≤ t := by
    by_cases low : t < 1-w
    · have x := OrderedRing.mul_pos (show 0 < 1-w-t by grind) (show 0 < 1-w+t by grind)
      have y := OrderedRing.mul_nonneg (show 0 ≤ h-1 by grind)
        (show 0 ≤ (1+w)^2 from OrderedRing.sq_nonneg)
      grind
    · grind
  let z := (s*(1+w)+t)/2
  have ze : z*2 = s*(1+w)+t := Field.div_mul_cancel (by grind)
  have sw := OrderedRing.mul_nonneg (show 0 ≤ s-1 by grind) (show 0 ≤ 1+w by grind)
  have z1 : 1 ≤ z := by grind
  have ge := OrderedRing.mul_nonneg (show 0 ≤ z-1 by grind) (show 0 ≤ z+1 by grind)
  have eq : z^2+w = z*s*(1+w) := by grind
  refine Or.inr ⟨small,show 1 ≤ z^2 by grind,?_⟩
  change (z^2+w)^2 = h*z^2*(1+w)^2
  rw [eq, ← S]
  grind

/-- The piecewise expression in Theorem 2. Here g is the minimum
squared slope ratio and w*g = h. The input pair s,t denotes the two
nonnegative roots in the second branch. -/
theorem gap_formula [DecidableLE R] {K h g w s t : R} (hK : 1 ≤ K) (hg : 1 ≤ g)
    (E : 4*K*h = (K+1)^2) (gap : w*g = h) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (S : s^2 = h) (T : t^2 = h*(1+w)^2-4*w) :
    let m := if 1 ≤ w then K*w else ((s*(1+w)+t)/2)^2
    Attainable K w m ∧ ∀ r, Attainable K w r → r ≤ m := by
  have hh := one_le_h hK E
  have hw : 0 < w := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < g by grind)).mp
    rw [gap]
    grind
  apply gap_optimal hK hw E
  split
  · exact Or.inl ⟨by assumption,rfl⟩
  · exact radical_value hK hw E (by grind) hs ht S T


/-- Scalar data of the dual tests for S = X ∪ A and its rival X ∪ B.
The inner products on X, A and B are x, y and z. Choose the sign on
B to reinforce x and the direction on B parallel to the weights.
The metric used for the tests is the original one divided by a
common positive factor. This multiplies both dual losses by that
factor, leaving the score comparison unchanged. -/
structure DualTests (K w sA sB lossS lossR : R) where
  c : R
  lo : 0 ≤ c
  hi : c ≤ 1
  a : R
  b : R
  d : R
  metric : Metric K c (normSq w c) a b d
  x : R
  y : R
  z : R
  cauchy : y^2 ≤ sA*(1-c)
  parallel : z^2 = sB*w*(1-c)
  sign : 0 ≤ x*z
  factor : R
  pos : 0 < factor
  maximizing : factor*lossS*a = (x+y)^2
  testing : (x+z)^2 ≤ factor*lossR*d

/-- Convert the exchange comparison on scores into the gap bound on
losses. The data concern just two dual witnesses. -/
theorem dual_bound {K h w m sA sB lossS lossR : R} (hK : 1 ≤ K) (hw : 0 < w)
    (E : 4*K*h = (K+1)^2) (value : GapValue K h w m)
    (scores : sA ≤ w*sB) (nn : 0 ≤ lossR)
    (tests : DualTests K w sA sB lossS lossR) : lossS ≤ m*lossR := by
  obtain ⟨c,lo,hi,a,b,d,M,x,y,z,cs,par,sgn,f,pf,opt,test⟩ := tests
  have cmp := OrderedRing.mul_le_mul_of_nonneg_right scores (show 0 ≤ 1-c by grind)
  have size : y^2 ≤ z^2 := by rw [par]; grind
  have dot : x*y ≤ x*z := by
    have sq := OrderedRing.mul_le_mul_of_nonneg_left size
      (show 0 ≤ x^2 from OrderedRing.sq_nonneg)
    by_cases bad : x*z < x*y
    · have := OrderedRing.mul_pos (show 0 < x*y-x*z by grind) (show 0 < x*y+x*z by grind)
      grind
    · grind
  have num : (x+y)^2 ≤ (x+z)^2 := by grind
  have pa : 0 < a := by have := M.lower₁; grind
  have eq : d/a*a = d := Field.div_mul_cancel (by grind)
  have r := gap_upper hK hw E value (r := d/a) ⟨c,a,b,d,lo,hi,M,eq.symm⟩
  have upper := OrderedRing.mul_le_mul_of_nonneg_right r (le_of_lt pa)
  rw [eq] at upper
  have result := OrderedRing.mul_le_mul_of_nonneg_left upper
    (OrderedRing.mul_nonneg (le_of_lt pf) nn)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pf).mp
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pa).mp
  rw [opt]
  grind

section Layers
open LatticeFiltration.NeuralPruning

variable {ι : Type} {X A B S T : List ι} {a b K g w h : R}

private theorem coord_le (M : Layer X a b) (hK : 1 ≤ K) (cap : b ≤ a*K)
    (E : 4*K*h = (K+1)^2) {i : ι} (hi : i ∈ X) :
    M.scale i ≤ h*M.score i := by
  have ha := M.pos
  have hb := M.high
  have ha' := M.low
  have hp := OrderedRing.mul_pos ha (show 0 < b by grind)
  have kt := OrderedRing.mul_nonneg (show 0 ≤ K-1 by grind) (show 0 ≤ b by grind)
  have slack := OrderedRing.mul_nonneg (show 0 ≤ a*K-b by grind)
    (show 0 ≤ b*K-a by grind)
  have sq := OrderedRing.mul_nonneg (show 0 ≤ K by grind)
    (show 0 ≤ (a+b-2)^2 from OrderedRing.sq_nonneg)
  have bound : inverse (M.coord i).modes ≤ h := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < 4*K by grind)).mp
    have old := OrderedRing.mul_le_mul_of_nonneg_left (chord ha (M.coord i))
      (show 0 ≤ 4*K by grind)
    rw [show 4*K*(a*b*h) = a*b*(4*K*h) by grind,E]
    grind
  have up := (price_bounds (M.edge i hi)).2
  have := OrderedRing.mul_le_mul_of_nonneg_left bound (M.nonneg i hi)
  grind

/-- An equal-cardinality exchange across a scale gap. No matching
information within either block is needed. -/
theorem score_exchange (M : Layer X a b) (hK : 1 ≤ K) (cap : b ≤ a*K)
    (hg : 1 ≤ g) (E : 4*K*h = (K+1)^2) (gap : w*g = h)
    (left : A.Sublist X) (right : B.Sublist X) (same : A.length = B.length)
    (sep : ∀ i ∈ A, ∀ j ∈ B, g*M.scale i ≤ M.scale j) :
    total M.score A ≤ w*total M.score B := by
  induction A generalizing B with
  | nil =>
    cases B
    · simp [total]; grind
    · simp at same
  | cons i A ih =>
    cases B with
    | nil => simp at same
    | cons j B =>
      have x := left.subset (List.mem_cons_self (a := i) (l := A))
      have y := right.subset (List.mem_cons_self (a := j) (l := B))
      have p := OrderedRing.mul_le_mul_of_nonneg_left (price_bounds (M.edge i x)).1
        (show 0 ≤ g by grind)
      have q := sep i (by simp) j (by simp)
      have r := coord_le M hK cap E y
      have head : M.score i ≤ w*M.score j := by
        apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < g by grind)).mp
        rw [show g*(w*M.score j) = w*g*M.score j by grind,gap]
        grind
      have tail := ih ((List.sublist_cons_self _ _).trans left)
        ((List.sublist_cons_self _ _).trans right) (by simpa using same)
        (fun i' hi j' hj => sep i' (by simp [hi]) j' (by simp [hj]))
      simp only [total,List.map_cons,List.sum_cons] at tail ⊢
      grind

/-- Compare layer losses using the two witnesses associated to S and T.
The caller supplies the exclusive parts A,B, their gap and the dual data.
The bound on their individual scores follows from the endpoint tests. -/
theorem layer_gap (M : Layer X a b) (hK : 1 ≤ K) (cap : b ≤ a*K)
    (hg : 1 ≤ g) (E : 4*K*h = (K+1)^2) (gap : w*g = h)
    (left : A.Sublist X) (right : B.Sublist X) (rival : T.Sublist X)
    (same : A.length = B.length) (sep : ∀ i ∈ A, ∀ j ∈ B, g*M.scale i ≤ M.scale j)
    (tests : DualTests K w (total M.score A) (total M.score B) (M.loss S) (M.loss T))
    {m : R} (value : GapValue K h w m) : M.loss S ≤ m*M.loss T := by
  have hw : 0 < w := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < g by grind)).mp
    rw [gap]
    have := one_le_h hK E
    grind
  exact dual_bound hK hw E value (score_exchange M hK cap hg E gap left right same sep)
    (M.trace_bounds rival).1 tests

end Layers

section Sharpness

/-- Normalize the limiting weight vector so that its rival part is Fq
and its inner product with p is d = qᵀFq. If the weight perturbation
is e, the exact rival expansion has linear term 2⟨e,q⟩ and quadratic
term eᵀ(F_R)⁻¹e. The stage only needs the lower test with p.
All loss values use the same normalization. -/
def NearTests (a d ε lossS lossR : R) : Prop :=
  ∃ ep eq err : R, -ε*d ≤ ep ∧ eq ≤ ε*d ∧ err ≤ ε*d ∧
    (d+ep)^2 ≤ a*lossS ∧ lossR = d+2*eq+err

/-- A finite accuracy certificate. In particular, arbitrarily small
positive tolerances yield every strict lower bound on the optimum. -/
theorem near_lower {a d ε lossS lossR m l : R}
    (pa : 0 < a) (pd : 0 < d) (ratio : d = m*a)
    (hl : 0 ≤ l) (budget : (2*m+3*l)*ε < m-l)
    (near : NearTests a d ε lossS lossR) : l*lossR < lossS := by
  obtain ⟨ep,eq,err,low,linear,quad,test,expansion⟩ := near
  have tight := OrderedRing.mul_le_mul_of_nonneg_left low (le_of_lt pd)
  have sq : 0 ≤ ep^2 := OrderedRing.sq_nonneg
  have lower : (1-2*ε)*d^2 ≤ a*lossS := by grind
  have upper : lossR ≤ (1+3*ε)*d := by grind
  have al := OrderedRing.mul_nonneg (le_of_lt pa) hl
  have first := OrderedRing.mul_le_mul_of_nonneg_left upper al
  have mid := OrderedRing.mul_lt_mul_of_pos_right budget (OrderedRing.mul_pos pa pd)
  have rewrite : (1-2*ε)*d^2 = (1-2*ε)*m*(a*d) := by grind
  rw [rewrite] at lower
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left pa).mp
  grind

/-- Conditional sharpness for any family of normalized stage and rival
losses. The approximation hypothesis asks for dual test data near a
maximizing two-vector metric at every tolerance. No approximation
ratio or limiting inequality on the two losses is a premise. -/
theorem gap_sharp {K h w m : R} (hK : 1 ≤ K) (hw : 0 < w)
    (E : 4*K*h = (K+1)^2) (value : GapValue K h w m)
    (family : R → R → Prop)
    (approx : ∀ c a b d : R, 0 ≤ c → c ≤ 1 → Metric K c (normSq w c) a b d →
      d = m*a → ∀ ε : R, 0 < ε →
        ∃ lossS lossR : R, family lossS lossR ∧ NearTests a d ε lossS lossR)
    {l : R} (hl : 0 ≤ l) (smaller : l < m) :
    ∃ lossS lossR : R, family lossS lossR ∧ l*lossR < lossS := by
  obtain ⟨c,a,b,d,lo,hi,M,ratio⟩ := gap_attained hK hw E value
  have pa : 0 < a := by have := M.lower₁; grind
  have pd : 0 < d := by rw [ratio]; exact OrderedRing.mul_pos (by grind) pa
  let ε := (m-l)/(4*m+6*l)
  have exactε : ε*(4*m+6*l) = m-l := Field.div_mul_cancel (by grind)
  have small : 0 < ε := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < 4*m+6*l by grind)).mp
    rw [exactε]
    grind
  obtain ⟨lossS,lossR,member,test⟩ := approx c a b d lo hi M ratio ε small
  exact ⟨lossS,lossR,member,near_lower pa pd ratio hl (by grind) test⟩

end Sharpness

end LatticeFiltration.NeuralGap
