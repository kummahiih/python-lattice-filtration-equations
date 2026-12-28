import LatticeFiltration.ShortSeparators

/-! When a collection of second rows reduces to one row, and a separate
decision-tree obstruction for uncertain answers. -/

namespace LatticeFiltration.RootCollisions

open TiedRoots

/-- A nonzero integer gap must grow by at least one unit. -/
private theorem short_rescaling {u v s i j : Nat}
    (pos : 0 < u) (lt : u < v) (bound : v*s ≤ u*s + 2*u + 2*v)
    (small : 4*j < s) (scale : i*v = j*u) : i = 0 ∧ j = 0 := by
  by_cases zero : i = 0
  · rw [zero, Nat.zero_mul] at scale
    exact ⟨zero, (Nat.mul_eq_zero.mp scale.symm).resolve_right (Nat.ne_of_gt pos)⟩
  have cmp := Nat.mul_lt_mul_of_pos_left lt (Nat.pos_of_ne_zero zero)
  rw [scale] at cmp
  have ij := Nat.lt_of_mul_lt_mul_right cmp
  have step := Nat.mul_le_mul_right v ij
  rw [Nat.succ_mul, scale] at step
  have increase : v ≤ j*(v-u) := by rw [Nat.mul_sub]; omega
  have upper : (v-u)*s ≤ 4*v := by rw [Nat.sub_mul]; omega
  have a := Nat.mul_le_mul_right s increase
  have b := Nat.mul_le_mul_left j upper
  have c := Nat.mul_lt_mul_of_pos_right small (show 0 < v by omega)
  rw [Nat.mul_assoc, Nat.mul_comm v s] at a
  rw [← Nat.mul_assoc j 4, Nat.mul_comm j 4] at b
  omega

private theorem half_count {x j : Nat} (hj : 3 ≤ j) (tie : x/3%2 = 0)
    (divides : j ∣ 3*(x/6)) : x/j%2 = 0 ∧ j*(x/j/2) = 3*(x/6) := by
  obtain ⟨k, hk⟩ := divides
  have pos : 0 < j := by omega
  have a : 2*k ≤ x/j := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [Nat.mul_assoc, Nat.mul_comm k j]; omega)
  have b : x/j < 2*k+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    rw [Nat.succ_mul, Nat.mul_assoc, Nat.mul_comm k j]; omega)
  rw [show x/j = 2*k by omega, show 2*k/2 = k by omega, hk]
  omega

/-- Shared multiples suffice even without the size restriction. -/
private theorem shared_row {x y j : Nat} (hx : 9 ≤ x) (lt : x < y)
    (hj : 3 ≤ j) (eq : roots 3 x = roots 3 y)
    (dx : j ∣ 3*(x/6)) (dy : j ∣ 3*(y/6)) : roots j x = roots j y := by
  have h : 1 < x := by omega
  obtain ⟨p,q,mass⟩ := (collision_iff h lt 3).mp eq
  have first : 3*(x/6)*E y = 3*(y/6)*E x := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at mass
    rw [Nat.mul_assoc, mass, Nat.mul_assoc]
  rw [collision_iff h lt j]
  obtain ⟨px,cx⟩ := half_count hj p dx
  obtain ⟨py,cy⟩ := half_count hj q dy
  refine ⟨px,py,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < j by omega)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, cx, cy, first]

/-- On one row-three fiber, sufficiently small second rows fail exactly
on pairs of divisible block starts. -/
theorem row_three_divisibility {x y j : Nat} (hx : 9 ≤ x) (lt : x < y)
    (hj : 3 ≤ j) (small : 2*j ≤ x.sqrt) (eq : roots 3 x = roots 3 y) :
    roots j x = roots j y ↔ j ∣ 3*(x/6) ∧ j ∣ 3*(y/6) := by
  have h : 1 < x := by omega
  obtain ⟨p,q,mass⟩ := (collision_iff h lt 3).mp eq
  have first : 3*(x/6)*E y = 3*(y/6)*E x := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at mass
    rw [Nat.mul_assoc, mass, Nat.mul_assoc]
  refine ⟨fun same => ?_, fun h => shared_row hx lt hj eq h.1 h.2⟩
  · obtain ⟨r,t,second⟩ := (collision_iff h lt j).mp same
    have pos : 0 < E x := Nat.lt_of_le_of_lt (Nat.zero_le _) (E_strict (by decide) h)
    have grow := E_strict (by omega : 0 < x) lt
    have bound : E y*x.sqrt ≤ E x*x.sqrt + 2*E x + 2*E y := by
      have := scale_bound h lt (by decide) eq
      omega
    have last : 2*(j*(y/j/2)) + y%j = y := by
      rw [Nat.mul_left_comm, show 2*(y/j/2) = y/j by omega, Nat.div_add_mod]
    have rem := Nat.mod_lt y (show 0 < j by omega)
    rw [← Nat.mul_right_inj (show j ≠ 0 by omega), ← Nat.mul_assoc, ← Nat.mul_assoc] at second
    have a := short_rescaling pos grow bound (by omega : 4*(3*(y/6) - j*(y/j/2)) < x.sqrt)
      (i := 3*(x/6) - j*(x/j/2)) (by rw [Nat.sub_mul, Nat.sub_mul, first, second])
    have b := short_rescaling pos grow bound (by omega : 4*(j*(y/j/2) - 3*(y/6)) < x.sqrt)
      (i := j*(x/j/2) - 3*(x/6)) (by rw [Nat.sub_mul, Nat.sub_mul, first, second])
    exact ⟨⟨x/j/2, by omega⟩, ⟨y/j/2, by omega⟩⟩

/-- Supply the common multiple via its universal divisibility property.
All second rows are taken together on the right. -/
theorem menu_iff {ι : Type} {x y J : Nat} (rows : ι → Nat)
    (hx : 9 ≤ x) (lt : x < y) (eq : roots 3 x = roots 3 y)
    (hr : ∀ i, 3 ≤ rows i) (hj : 3 ≤ J) (small : 2*J ≤ x.sqrt)
    (lcm : ∀ m, J ∣ m ↔ ∀ i, rows i ∣ m) :
    roots J x = roots J y ↔ ∀ i, roots (rows i) x = roots (rows i) y := by
  have le (i : ι) := Nat.le_of_dvd (show 0 < J by omega) ((lcm J).mp (Nat.dvd_refl J) i)
  have criterion (i : ι) := row_three_divisibility hx lt (hr i)
    (show 2*rows i ≤ x.sqrt by have := le i; omega) eq
  simp only [row_three_divisibility hx lt hj small eq, lcm, criterion, forall_and]

/-- A bound on live odd rows available for the entire remaining fiber.
Use x equal to the least candidate. The statement also works on tails. -/
def FiberMenu (B : Nat) : Prop :=
  ∀ x : Nat, 9 ≤ x → x/3%2 = 0 →
    ∃ j, 3 ≤ j ∧ j ≤ x ∧ j%2 = 1 ∧ j ≤ B ∧
      ∀ y z : Nat, x ≤ y → x ≤ z → roots 3 x = roots 3 y → roots 3 x = roots 3 z →
        roots j y = roots j z → y = z

/-- Different pairs may use different rows, even in a single fiber. -/
def PairMenu (B : Nat) : Prop :=
  ∀ x y : Nat, 9 ≤ x → x < y → roots 3 x = roots 3 y →
    ∃ j, 3 ≤ j ∧ j ≤ x ∧ j%2 = 1 ∧ j ≤ B ∧ roots j x ≠ roots j y

/-- No row-three collision with both block indices divisible by M. -/
def Omitted (M : Nat) : Prop :=
  ∀ x y : Nat, 9 ≤ x → x < y → roots 3 x = roots 3 y → M ∣ x/6 → M ∣ y/6 → False

theorem FiberMenu.pairs {B : Nat} (h : FiberMenu B) : PairMenu B := by
  intro x y hx lt eq
  have p := ((collision_iff (by omega : 1 < x) lt 3).mp eq).1
  obtain ⟨j,hj,lo,odd,b,works⟩ := h x hx p
  exact ⟨j,hj,lo,odd,b,fun same =>
    (Nat.ne_of_lt lt) (works x y (Nat.le_refl _) (Nat.le_of_lt lt) rfl eq same)⟩

private theorem odd_multiple (B : Nat) :
    ∃ M : Nat, M%2 = 1 ∧ ∀ j : Nat, j%2 = 1 → j ≤ B → j ∣ M := by
  induction B with
  | zero => exact ⟨1,rfl,by intros; omega⟩
  | succ B ih =>
    obtain ⟨M,odd,all⟩ := ih
    by_cases h : (B+1)%2 = 1
    · refine ⟨M*(B+1),by rw [Nat.mul_mod, odd, h],?_⟩
      intro j hj le
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_trans (all j hj (by omega)) (Nat.dvd_mul_right _ _)
    · exact ⟨M,odd,fun j hj _ => all j hj (by omega)⟩

theorem PairMenu.omission {B : Nat} (h : PairMenu B) :
    ∃ M : Nat, M%2 = 1 ∧ Omitted M := by
  obtain ⟨M,odd,all⟩ := odd_multiple B
  refine ⟨M,odd,?_⟩
  intro x y hx lt eq dx dy
  obtain ⟨j,hj,_,oddj,b,diff⟩ := h x y hx lt eq
  have div := all j oddj b
  exact diff (shared_row hx lt hj eq
    (Nat.dvd_trans div (Nat.dvd_trans dx (Nat.dvd_mul_left _ _)))
    (Nat.dvd_trans div (Nat.dvd_trans dy (Nat.dvd_mul_left _ _))))

/-- Use 3M at every sufficiently large minimum and a diameter bound below. -/
theorem Omitted.menu {M : Nat} (h : Omitted M) (odd : M%2 = 1) :
    FiberMenu (96*M) := by
  intro x hx tie
  let J := 3*M
  have hj : 3 ≤ J := by unfold J; omega
  have size : J ≤ 96*M := by unfold J; omega
  by_cases large : 2*J ≤ x.sqrt
  · have le := Nat.le_trans (Nat.le_mul_of_pos_left x.sqrt (by omega)) (Nat.sqrt_le x)
    refine ⟨J,hj,by omega,by unfold J; omega,size,?_⟩
    have separate (y z : Nat) (hy : x ≤ y) (lt : y < z)
        (eq : roots 3 y = roots 3 z) (same : roots J y = roots J z) : False := by
      have sy : 2*J ≤ y.sqrt := by
        by_cases k : y.sqrt < x.sqrt
        · have := Nat.mul_le_mul k k
          have := Nat.lt_succ_sqrt y
          have := Nat.sqrt_le x
          omega
        · omega
      obtain ⟨dy,dz⟩ := (row_three_divisibility (by omega) lt hj sy eq).mp same
      exact h y z (by omega) lt eq
        ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp dy)
        ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp dz)
    intro y z hy hz ey ez same
    rcases Nat.lt_trichotomy y z with lt | e | gt
    · exact False.elim (separate y z hy lt (ey.symm.trans ez) same)
    · exact e
    · exact False.elim (separate z y hz gt (ez.symm.trans ey) same.symm)
  · by_cases mid : 32 ≤ x.sqrt
    · let j := 5*x.sqrt + ((5*x.sqrt+1)%2)
      have low := Nat.le_trans (Nat.mul_le_mul_right x.sqrt mid) (Nat.sqrt_le x)
      have live : j ≤ x := by unfold j; omega
      refine ⟨j, by unfold j; omega, live, by unfold j; omega, ?_, ?_⟩
      · unfold j
        unfold J at large
        omega
      · intro y z hy hz ey ez same
        exact separates_interval (by omega : 1 < x) (by unfold j; omega : 0 < j) live
          (by unfold j; omega : x + 5*x.sqrt ≤ x+j) hy (short_diameter mid hy ey)
          hz (short_diameter mid hz ez) same
    · have upper := Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt x)
        (Nat.mul_le_mul (Nat.lt_of_not_ge mid) (Nat.lt_of_not_ge large))
      have f := followup_count hx tie (Nat.le_refl x) rfl
      refine ⟨followup x, f.1, by unfold followup; omega, f.2.1, ?_, ?_⟩
      · unfold J at upper
        unfold followup
        omega
      · exact fun _ _ hy hz ey ez same => row_three_tied_followup hx tie hy hz ey ez same

/-- The two quantifier orders agree for *existence of a bound*.
The same numerical bound need not be preserved. -/
theorem finite_menu_iff :
    (∃ B, FiberMenu B) ↔ ∃ M : Nat, M%2 = 1 ∧ Omitted M := by
  constructor
  · rintro ⟨_,h⟩
    exact h.pairs.omission
  · rintro ⟨M,odd,h⟩
    exact ⟨_, h.menu odd⟩

end LatticeFiltration.RootCollisions

namespace LatticeFiltration.Decisions

/-- A test can occur more than once. Values need not be deterministic. -/
inductive Tree (ι α β : Type) where
  | answer (value : β)
  | ask (test : ι) (next : α → Tree ι α β)

variable {ι α β X : Type} (allows : ι → X → α → Prop) (q : X → β)

/-- Every branch compatible with a fixed state has to give its target. -/
def Safe (x : X) : Tree ι α β → Prop
  | .answer b => q x = b
  | .ask i next => ∀ a, allows i x a → Safe x (next a)

/-- Repetition and adaptation cannot resolve two different targets with
a common possible answer at each test, given arbitrary compatible replies. -/
theorem common_answers {x y : X} (common : ∀ i, ∃ a, allows i x a ∧ allows i y a)
    (tree : Tree ι α β) (hx : Safe allows q x tree) (hy : Safe allows q y tree) :
    q x = q y := by
  induction tree with
  | answer b => exact Eq.trans hx (Eq.symm hy)
  | ask i next ih =>
    obtain ⟨a,ma,mb⟩ := common i
    exact ih a (hx a ma) (hy a mb)

end LatticeFiltration.Decisions
