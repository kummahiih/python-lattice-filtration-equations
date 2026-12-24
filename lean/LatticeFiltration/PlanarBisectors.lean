import GaussReduction

/-! CCXVIII. Planar Voronoi inequalities in an obtuse chart.
The dual coordinates X,Y stand for twice the inner products against
the two basis vectors. Work over integers after common scaling. The
lattice coefficients m,n are always unscaled integers. -/

namespace LatticeFiltration.PlanarBisectors

open GaussReduction

def Band (w t : Int) : Prop := -w ≤ t ∧ t ≤ w

/-- The pairs of bisectors for the two generators and their sum. -/
def Six (a b c X Y : Int) : Prop :=
  Band a X ∧ Band c Y ∧ Band (a+c+2*b) (X+Y)

variable {a b c X Y : Int}

/-- Split the dual coordinates across the three nonnegative conorms.
The lower endpoint of the intersection of the three allowed intervals
is already integral. -/
theorem split_iff (hp : 0 ≤ a+b) (hq : 0 ≤ c+b) (hr : b ≤ 0) :
    Six a b c X Y ↔
      ∃ T : Int, Band (a+b) (X-T) ∧ Band (c+b) (Y+T) ∧ Band (-b) T := by
  unfold Six Band
  constructor
  · intro h
    exact ⟨max b (max (X-a-b) (-Y-c-b)), by omega⟩
  · rintro ⟨T, h⟩
    omega

private theorem positive_bound {w t i : Int} (hw : 0 ≤ w) (ht : t ≤ w)
    (hi : 0 < i) :
    t*i ≤ w*(i*i) ∧ (0 < w → t*i = w*(i*i) → i = 1) := by
  have h₁ := Int.mul_nonneg (show 0 ≤ w-t by omega) (show 0 ≤ i by omega)
  have h₂ := Int.mul_nonneg hw (Int.mul_nonneg (show 0 ≤ i-1 by omega)
    (show 0 ≤ i by omega))
  have he : w*(i*i)-t*i = (w-t)*i+w*((i-1)*i) := by grind
  refine ⟨by omega, ?_⟩
  intro hw' ht'
  by_cases h : i = 1
  · exact h
  · have := Int.mul_pos hw' (Int.mul_pos (show 0 < i-1 by omega) hi)
    omega

private theorem scalar_bound {w t : Int} (h : Band w t) (i : Int) :
    t*i ≤ w*(i*i) ∧ (0 < w → t*i = w*(i*i) → Band 1 i) := by
  unfold Band at *
  by_cases hi : 0 < i
  · have := positive_bound (by omega) h.2 hi
    omega
  by_cases hz : i = 0
  · simp [hz]
  · have hb := positive_bound (show 0 ≤ w by omega)
      (show -t ≤ w by omega) (show 0 < -i by omega)
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hb
    omega

theorem conorm_identity (a b c m n : Int) :
    norm a b c m n = (a+b)*(m*m)+(c+b)*(n*n)+(-b)*((m-n)*(m-n)) := by
  unfold norm
  grind

/-- All lattice halfspaces, with a bound on the coefficients at equality.
A zero conorm removes exactly the corresponding coefficient test. -/
theorem bound (hp : 0 ≤ a+b) (hq : 0 ≤ c+b) (hr : b ≤ 0)
    (h : Six a b c X Y) (m n : Int) :
    X*m + Y*n ≤ norm a b c m n ∧
    (X*m + Y*n = norm a b c m n →
      (0 < a+b → Band 1 m) ∧ (0 < c+b → Band 1 n) ∧ (b < 0 → Band 1 (m-n))) := by
  obtain ⟨T,hP,hS,hT⟩ := (split_iff hp hq hr).mp h
  obtain ⟨hm,em⟩ := scalar_bound hP m
  obtain ⟨hn,en⟩ := scalar_bound hS n
  obtain ⟨hd,ed⟩ := scalar_bound hT (m-n)
  rw [conorm_identity, show X*m + Y*n = (X-T)*m+(Y+T)*n+T*(m-n) by grind]
  refine ⟨by omega, fun _ => ⟨fun h₁ => em h₁ (by omega), fun h₂ => en h₂ (by omega), ?_⟩⟩
  intro h₃
  exact ed (by omega) (by omega)

/-- No cutoff on the omitted lattice vectors. The zero vector contributes
the tautology 0 ≤ 0. -/
theorem six_iff (hp : 0 ≤ a+b) (hq : 0 ≤ c+b) (hr : b ≤ 0) :
    Six a b c X Y ↔ ∀ m n : Int, X*m + Y*n ≤ norm a b c m n := by
  constructor
  · exact fun h m n => (bound hp hq hr h m n).1
  · intro h
    have hu := h 1 0
    have hu' := h (-1) 0
    have hv := h 0 1
    have hv' := h 0 (-1)
    have hw := h 1 1
    have hw' := h (-1) (-1)
    simp [norm] at hu hu' hv hv' hw hw'
    unfold Six Band
    omega

/-- At the point (x/d,y/d) the common positive denominator scales the
bisector thresholds. This compares the two squared distances directly. -/
theorem nearest_iff (hp : 0 ≤ a+b) (hq : 0 ≤ c+b) (hr : b ≤ 0)
    (x y d : Int) (hd : 0 < d) :
    (∀ m n : Int, norm a b c x y ≤ norm a b c (x-d*m) (y-d*n)) ↔
      Six (d*a) (d*b) (d*c) (2*(a*x+b*y)) (2*(b*x+c*y)) := by
  have hd' : 0 ≤ d := by omega
  have hp' : 0 ≤ d*a+d*b := by rw [← Int.mul_add]; exact Int.mul_nonneg hd' hp
  have hq' : 0 ≤ d*c+d*b := by rw [← Int.mul_add]; exact Int.mul_nonneg hd' hq
  have hr' : d*b ≤ 0 := by
    have h := Int.mul_nonneg hd' (show 0 ≤ -b by omega)
    rw [Int.mul_neg] at h
    omega
  rw [six_iff hp' hq' hr']
  apply forall_congr'
  intro m
  apply forall_congr'
  intro n
  have he : norm a b c (x-d*m) (y-d*n) - norm a b c x y =
      norm (d*a) (d*b) (d*c) m n * d - (2*(a*x+b*y)*m+2*(b*x+c*y)*n) * d := by
    unfold norm
    grind
  constructor
  · intro h
    apply Int.le_of_mul_le_mul_right _ hd
    omega
  · intro h
    have := Int.mul_le_mul_of_nonneg_right h hd'
    omega

theorem antipodal : Six a b c (-X) (-Y) ↔ Six a b c X Y := by
  unfold Six Band
  omega

/-- Complete boundary intervals in dual coordinates. Their widths are
twice the respective conorms c+b, a+b and −b. -/
theorem faces (hp : 0 ≤ a+b) (hq : 0 ≤ c+b) (hr : b ≤ 0) (t : Int) :
    (Six a b c a t ↔ -c ≤ t ∧ t ≤ c+2*b) ∧
    (Six a b c t c ↔ -a ≤ t ∧ t ≤ a+2*b) ∧
    (Six a b c t (a+c+2*b-t) ↔ a+2*b ≤ t ∧ t ≤ a) := by
  unfold Six Band
  omega

/-- Four times the determinant times the squared norm in primal coordinates. -/
def energy (a b c X Y : Int) : Int := norm c (-b) a X Y

theorem dual_energy (a b c x y : Int) :
    energy a b c (2*(a*x+b*y)) (2*(b*x+c*y)) =
      4*(a*c-b*b)*norm a b c x y := by
  unfold energy norm
  grind

/-- At the rectangular degeneration some of these points coincide. -/
def Corner (a b c X Y : Int) : Prop :=
  (X = a ∧ Y = -c) ∨ (X = a ∧ Y = c+2*b) ∨ (X = a+2*b ∧ Y = c) ∨
  (X = -a ∧ Y = c) ∨ (X = -a ∧ Y = -c-2*b) ∨ (X = -a-2*b ∧ Y = -c)

/-- Three square slacks and two products excluding the two incompatible
sign choices for the three split coordinates. -/
theorem radius_gap (a b c X Y T : Int) :
    a*c*(a+c+2*b) - energy a b c X Y =
      c*((a+b)-(X-T))*((a+b)+(X-T)) +
      a*((c+b)-(Y+T))*((c+b)+(Y+T)) +
      (a+c+2*b)*(-b-T)*(-b+T) +
      ((a+b)-(X-T))*((c+b)+(Y+T))*(-b+T) +
      ((a+b)+(X-T))*((c+b)-(Y+T))*(-b-T) := by
  unfold energy norm
  grind

private theorem triple {x y z : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x*y*z := Int.mul_nonneg (Int.mul_nonneg hx hy) hz

private theorem sum_zero {u v w s t : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ u+v+w+s+t ∧
    (u+v+w+s+t = 0 → u = 0 ∧ v = 0 ∧ w = 0 ∧ s = 0 ∧ t = 0) := by
  omega

private theorem endpoint {u w t : Int} (hu : 0 < u) (h : u*(w-t)*(w+t) = 0) :
    t = w ∨ t = -w := by
  simp only [Int.mul_eq_zero] at h
  omega

private theorem corner_energy (corner : Corner a b c X Y) :
    energy a b c X Y = a*c*(a+c+2*b) := by
  rcases corner with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    unfold energy norm <;> grind

/-- The upper bound and its equality cases use no convexity theorem.
Strict positivity of a+b and c+b holds even at the Gauss ties. -/
theorem radius (hp : 0 < a+b) (hq : 0 < c+b) (hr : b ≤ 0)
    (h : Six a b c X Y) :
    energy a b c X Y ≤ a*c*(a+c+2*b) ∧
      (energy a b c X Y = a*c*(a+c+2*b) ↔ Corner a b c X Y) := by
  obtain ⟨T,hP,hS,hT⟩ := (split_iff (by omega) (by omega) hr).mp h
  unfold Band at hP hS hT
  have P₁ : 0 ≤ (a+b)-(X-T) := by omega
  have P₂ : 0 ≤ (a+b)+(X-T) := by omega
  have S₁ : 0 ≤ (c+b)-(Y+T) := by omega
  have S₂ : 0 ≤ (c+b)+(Y+T) := by omega
  have T₁ : 0 ≤ -b-T := by omega
  have T₂ : 0 ≤ -b+T := by omega
  obtain ⟨nonneg,zero⟩ := sum_zero
    (triple (show 0 ≤ c by omega) P₁ P₂)
    (triple (show 0 ≤ a by omega) S₁ S₂)
    (triple (show 0 ≤ a+c+2*b by omega) T₁ T₂)
    (triple P₁ S₂ T₂) (triple P₂ S₁ T₁)
  rw [← radius_gap] at nonneg zero
  refine ⟨by omega, ?_, corner_energy⟩
  intro eq
  obtain ⟨zP,zS,zT,z₁,z₂⟩ := zero (by omega)
  have eP := endpoint (by omega) zP
  have eS := endpoint (by omega) zS
  have eT := endpoint (by omega) zT
  rcases eP with eP|eP <;> rcases eS with eS|eS
  · rcases eT with eT|eT
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  · simp only [Int.mul_eq_zero] at z₂
    exact .inl ⟨by omega, by omega⟩
  · simp only [Int.mul_eq_zero] at z₁
    exact .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  · rcases eT with eT|eT
    · exact .inr (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))

theorem corner_feasible (hp : 0 ≤ a+b) (hq : 0 ≤ c+b) (hr : b ≤ 0)
    (h : Corner a b c X Y) : Six a b c X Y := by
  unfold Corner at h
  unfold Six Band
  omega

/-- For the projected product on the first generator and the quotient,
the numerators of 4 times the squared covering radius improvement and
12 times the mean squared error improvement, with denominator A*D. -/
theorem projected_gaps (p q r A D : Int) (ha : A = p+r) (hd : D = A*q+p*r) :
    (A*A+D)*D-A*((p+q+r)*D-p*q*r) = p*r*(2*D-p*r) ∧
    (A*A+D)*D-A*((p+q+r)*D+p*q*r) = p*r*(p*r) := by
  subst A D
  constructor <;> grind

private theorem squares_iff {s t : Int} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s*s = t*t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have he : (s-t)*(s+t) = s*s-t*t := by grind
  have hz := Int.mul_eq_zero.mp (show (s-t)*(s+t) = 0 by omega)
  omega

/-- Either gap identifies the product of the two conorms incident to
the marked generator when D is fixed. Here u=p*r lies between 0 and
D because D−u=(p+r)*q. -/
theorem gap_rigidity {D u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ D) (hv' : v ≤ D) :
    (u*(2*D-u) = v*(2*D-v) ↔ u = v) ∧ (u*u = v*v ↔ u = v) := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h]⟩, squares_iff hu hv⟩
  have he : (D-u)*(D-u) - (D-v)*(D-v) = v*(2*D-v) - u*(2*D-u) := by grind
  have := (squares_iff (show 0 ≤ D-u by omega) (show 0 ≤ D-v by omega)).mp (by omega)
  omega

/-- With A and D fixed, only the exchange of the two incident conorms
remains. The nonzero A is needed to recover the opposite conorm. -/
theorem marked_iff {p q r s t w : Int}
    (ha : p+r = s+w) (hna : p+r ≠ 0) (hd : (p+r)*q+p*r = (s+w)*t+s*w) :
    p*r = s*w ↔ q = t ∧ ((p = s ∧ r = w) ∨ (p = w ∧ r = s)) := by
  constructor
  · intro h
    have eq₁ : (p+r)*(q-t) = 0 := by
      rw [ha] at hd
      rw [Int.mul_sub, ha]
      omega
    have eq₂ : (p-s)*(p-w) = 0 := by
      have he : (p-s)*(p-w) = p*((p+r)-(s+w)) + (s*w-p*r) := by grind
      rw [he, ha, h]
      simp
    have := Int.mul_eq_zero.mp eq₁
    have := Int.mul_eq_zero.mp eq₂
    omega
  · rintro ⟨_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · rfl
    · exact Int.mul_comm _ _

end LatticeFiltration.PlanarBisectors
