import LatticeFiltration.ShiftedProfiles

/-! CCXVII, supplementary results. Work in a single denominator-cleared
stage. H and K represent the two summands *after* scaling. Dropping
the first r coordinates is projection modulo the preceding stage. -/

namespace LatticeFiltration.ShiftedSections

open GlueExtension

variable {n : Nat} {d : Int}

def diff (x y : Vec n) : Vec n := fun i => x i - y i

def early (r : Nat) (x : Vec n) : Prop :=
  ∀ i, r ≤ i.val → x i = 0

def sameTail (r : Nat) (x y : Vec n) : Prop :=
  ∀ i, r ≤ i.val → x i = y i

theorem diff_mem (H : Numerators n d) {x y : Vec n} (hx : H.mem x) (hy : H.mem y) :
    H.mem (diff x y) := by
  have e : diff x y = add x (scale (-1) y) := by
    funext i
    simp [diff, add, scale, Int.sub_eq_add_neg]
  rw [e]
  exact H.add_mem _ _ hx (H.scale_mem _ _ hy)

/-- Membership in the sum of the two sections, using differences. -/
def generated (H K : Numerators n d) (r : Nat) (v : Vec n) : Prop :=
  ∃ a b, H.mem a ∧ K.mem b ∧ early r a ∧ early r b ∧ diff a b = v

def commonLift (H K : Numerators n d) (r : Nat) (x : Vec n) : Prop :=
  ∃ z, H.mem z ∧ K.mem z ∧ sameTail r z x

/-- Eliminate a pair of earlier corrections in favor of a common lift.
The backward implication constructs both corrections from the lift. -/
theorem split_iff_lift (H K : Numerators n d) (r : Nat) {x y : Vec n}
    (hx : H.mem x) (hy : K.mem y) (h : sameTail r x y) :
    generated H K r (diff x y) ↔ commonLift H K r x := by
  constructor
  · rintro ⟨a, b, ha, hb, ea, _, e⟩
    have eq : diff x a = diff y b := by
      funext i
      have hi := congrFun e i
      simp only [diff] at hi ⊢
      omega
    refine ⟨diff x a, diff_mem H hx ha, eq.symm ▸ diff_mem K hy hb, ?_⟩
    intro i hi
    simp [diff, ea i hi]
  · rintro ⟨z, hz, hz', tail⟩
    refine ⟨_, _, diff_mem H hx hz, diff_mem K hy hz', ?_, ?_, ?_⟩
    · intro i hi
      simp [diff, tail i hi]
    · intro i hi
      simp [diff, tail i hi, h i hi]
    · funext i
      simp only [diff]
      omega

/-- Equality of the two section defect classes is exactly equality of
the common projected classes modulo the projected intersection. -/
theorem same_class_iff (H K : Numerators n d) (r : Nat) {x y u v : Vec n}
    (hx : H.mem x) (hy : K.mem y) (hu : H.mem u) (hv : K.mem v)
    (h : sameTail r x y) (g : sameTail r u v) :
    generated H K r (diff (diff x y) (diff u v)) ↔ commonLift H K r (diff x u) := by
  have e : diff (diff x y) (diff u v) = diff (diff x u) (diff y v) := by
    funext i
    simp only [diff]
    omega
  rw [e]
  apply split_iff_lift H K r (diff_mem H hx hu) (diff_mem K hy hv)
  intro i hi
  simp [diff, h i hi, g i hi]

/-- Every difference in the earlier stage splits there iff projection
takes the intersection onto the intersection of the images. -/
theorem section_iff (H K : Numerators n d) (r : Nat) :
    (∀ x y, H.mem x → K.mem y → early r (diff x y) → generated H K r (diff x y)) ↔
    (∀ x, H.mem x → (∃ y, K.mem y ∧ sameTail r x y) → commonLift H K r x) := by
  constructor
  · rintro split x hx ⟨y, hy, h⟩
    apply (split_iff_lift H K r hx hy h).mp
    apply split x y hx hy
    intro i hi
    simp [diff, h i hi]
  · intro lift x y hx hy e
    have h : sameTail r x y := by
      intro i hi
      have he := e i hi
      simp only [diff] at he
      omega
    exact (split_iff_lift H K r hx hy h).mpr (lift x hx ⟨y, hy, h⟩)

open LocalDegrees ShiftedProfiles

/-- Decompose the distance to the cut into a signed part and the
overshoot. There is no ordering assumption on the entries. -/
theorem cut_balance (a : Nat → Int) (r : Nat) (t : Int) :
    profile a r t + prefixSum a r =
      r * t + prefixSum (fun i => max 0 (a i - t)) r := by
  unfold profile
  induction r with
  | zero => simp [prefixSum]
  | succ r ih =>
    simp only [prefixSum, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

private theorem overshoot (a : Nat → Int) (r : Nat) (t : Int) :
    0 ≤ prefixSum (fun i => max 0 (a i - t)) r ∧
    (prefixSum (fun i => max 0 (a i - t)) r = 0 ↔ ∀ i, i < r → a i ≤ t) := by
  induction r with
  | zero => simp [prefixSum]
  | succ r ih =>
    simp only [prefixSum]
    refine ⟨by omega, ?_⟩
    constructor
    · intro e i hi
      have h := ih.2.mp (by omega)
      by_cases he : i = r
      · subst i; omega
      · exact h i (by omega)
    · intro h
      have first := ih.2.mpr (fun i hi => h i (by omega))
      have last := h r (by omega)
      omega

/-- A threshold separating the first r entries from the rest evaluates
the rank-r partial sum exactly. -/
theorem separating_cut (a : Nat → Int) (r k : Nat) (t : Int)
    (lo : ∀ i, i < r → a i ≤ t) (hi : ∀ i, r ≤ i → i < r+k → t ≤ a i) :
    profile a (r+k) t + prefixSum a r = r * t := by
  induction k with
  | zero =>
    have e := cut_balance a r t
    rw [(overshoot a r t).2.mpr lo, Int.add_zero] at e
    exact e
  | succ k ih =>
    have e := ih (fun i h g => hi i h (by omega))
    have last := hi (r+k) (by omega) (by omega)
    unfold profile at e ⊢
    rw [Nat.add_succ, prefixSum]
    omega

/-- u is the section list. Only profile domination at one separating
cut is needed. The interpretation of the hypothesis by lattice indices
and the construction of Smith bases are outside this model. -/
theorem section_bound (a u : Nat → Int) (r k : Nat) (t : Int)
    (lo : ∀ i, i < r → a i ≤ t) (hi : ∀ i, r ≤ i → i < r+k → t ≤ a i)
    (dom : profile u r t ≤ profile a (r+k) t) :
    prefixSum a r ≤ prefixSum u r ∧
    (prefixSum a r = prefixSum u r →
      profile u r t = profile a (r+k) t ∧ ∀ i, i < r → u i ≤ t) := by
  have full := separating_cut a r k t lo hi
  have part := cut_balance u r t
  have h := overshoot u r t
  refine ⟨by omega, fun _ => ⟨by omega, h.2.mp (by omega)⟩⟩

end LatticeFiltration.ShiftedSections
