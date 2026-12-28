import LatticeFiltration.ObservationDecisions

/-! Primitive indices and a divisibility test independent of the second row's size.
The shortness hypothesis concerns only the first pair of block indices. -/
namespace LatticeFiltration.RootCollisions
open TiedRoots

/-- Two proportional integer columns share the same primitive direction. -/
theorem primitive_scale {a c u v : Nat} (ha : 0 < a) (red : a.Coprime c)
    (eq : a*v = c*u) : ∃ t, u = a*t ∧ v = c*t := by
  obtain ⟨t, h⟩ := red.dvd_of_dvd_mul_left (show a ∣ c*u from ⟨v, eq.symm⟩)
  refine ⟨t, h, Nat.mul_left_cancel ha ?_⟩
  rw [eq, h, Nat.mul_left_comm]

/-- Every proposed increment has to be a multiple of the primitive step,
with its multiplier fixed by the first value. -/
theorem primitive_step {a b u v : Nat} (ha : 0 < a) (red : a.Coprime (a+b)) :
    a*v = (a+b)*u ↔ ∃ t, u = a*t ∧ v = u + b*t := by
  constructor
  · intro eq
    obtain ⟨t,h,h'⟩ := primitive_scale ha red eq
    exact ⟨t,h,by rw [h', Nat.add_mul, h]⟩
  · rintro ⟨t, h, h'⟩
    rw [h', h, ← Nat.add_mul, Nat.mul_left_comm]

/-- The upper cutoff lies in two short blocks. A positive multiple of
the primitive upper index in the second count forces alignment. -/
theorem primitive_alignment {c G j y t : Nat}
    (hc : 2 ≤ c) (short : G ≤ 2*c) (pos : 0 < t)
    (lo : 2*(G*c) ≤ y) (hi : y ≤ 2*(G*c)+2)
    (left : 2*(j*t*c) ≤ y) (right : y < 2*(j*t*c)+j) :
    G = j*t := by
  have le : j ≤ j*t := Nat.le_mul_of_pos_right j pos
  rcases Nat.lt_trichotomy G (j*t) with h | h | h
  · have cmp := Nat.mul_le_mul_right c h
    rw [Nat.succ_mul] at cmp
    omega
  · exact h
  · have cmp := Nat.mul_le_mul_right c h
    rw [Nat.succ_mul] at cmp
    omega

/-- Given the quadratic gap bound, a second live row fails precisely
on the divisors of three times the gcd, however large the row. -/
theorem all_live_iff {x y j : Nat} (hx : 9 ≤ x) (lt : x < y)
    (eq : roots 3 x = roots 3 y) (hj : 3 ≤ j) (live : j ≤ x)
    (short : 3*(y/6-x/6)*(y/6-x/6) ≤ 2*(y/6)) :
    roots j x = roots j y ↔ j ∣ 3*Nat.gcd (x/6) (y/6) := by
  let k := x/6
  let l := y/6
  let g := Nat.gcd k l
  let a := k/g
  let c := l/g
  have h : 1 < x := by omega
  obtain ⟨_,q,e⟩ := (collision_iff h lt 3).mp eq
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at e
  change k*E y = l*E x at e
  have hk : 0 < k := by unfold k; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hka : g*a = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)
  have hlc : g*c = l := Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)
  have grow := Nat.mul_lt_mul_of_pos_left (E_strict (by omega : 0 < x) lt) hk
  rw [e] at grow
  have kl : k < l := Nat.lt_of_mul_lt_mul_right grow
  have ha : 0 < a := Nat.pos_of_ne_zero (fun z => by rw [z, Nat.mul_zero] at hka; omega)
  have ac : a < c := Nat.lt_of_mul_lt_mul_left (by rw [hka,hlc]; exact kl : g*a < g*c)
  have gs : 3*g ≤ 2*c := by
    have d : g ≤ l-k := Nat.le_of_dvd (by omega)
      (Nat.dvd_sub (Nat.gcd_dvd_right k l) (Nat.gcd_dvd_left k l))
    apply Nat.le_of_mul_le_mul_right _ hg
    rw [Nat.mul_assoc 2, Nat.mul_comm c, hlc]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 d) d) short
  constructor
  · intro same
    obtain ⟨_,ty,e'⟩ := (collision_iff h lt j).mp same
    have pos : 0 < E x := Nat.lt_of_le_of_lt (Nat.zero_le _) (E_strict (by decide) h)
    have cross : a*(y/j/2) = c*(x/j/2) := by
      apply Nat.mul_left_cancel hg
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, hka, hlc]
      apply Nat.mul_right_cancel pos
      rw [Nat.mul_assoc, ← e', Nat.mul_left_comm, e, Nat.mul_left_comm, Nat.mul_assoc]
    obtain ⟨t,_,ct⟩ := primitive_scale ha (Nat.coprime_div_gcd_div_gcd hg) cross
    have jp : 0 < j := by omega
    have one : 1 ≤ y/j := (Nat.le_div_iff_mul_le jp).mpr (by omega)
    have ht : 0 < t := Nat.pos_of_ne_zero (fun z => by rw [z, Nat.mul_zero] at ct; omega)
    have block : 2*(j*t*c) + y%j = y := by
      rw [Nat.mul_assoc j, Nat.mul_comm t, ← ct, Nat.mul_left_comm,
          show 2*(y/j/2) = y/j by omega, Nat.div_add_mod]
    have rem := Nat.mod_lt y jp
    have start : 2*(3*g*c) = 6*(y/6) := by rw [Nat.mul_assoc 3, hlc]; omega
    exact ⟨t, primitive_alignment (by omega : 2 ≤ c) gs ht
      (by rw [start]; omega : 2*(3*g*c) ≤ y) (by rw [start]; omega) (by omega) (by omega)⟩
  · intro div
    rw [← Nat.gcd_mul_left] at div
    exact shared_row hx lt hj eq
      (Nat.dvd_trans div (Nat.gcd_dvd_left _ _)) (Nat.dvd_trans div (Nat.gcd_dvd_right _ _))

end LatticeFiltration.RootCollisions

namespace LatticeFiltration.OneBlock

variable {α : Type}

/-- Every point outside B has its own reading. -/
def ConstantOn (B : α → Prop) (f : α → Int) : Prop :=
  ∀ x y, B x → B y → f x = f y

/-- Two readings each with at most one ambiguous block have no integer
synthesis obstruction. Iterate using the intersection as the new block. -/
theorem sum_iff (B C : α → Prop) (f : α → Int) :
    ConstantOn (fun x => B x ∧ C x) f ↔
      ∃ u v : α → Int, ConstantOn B u ∧ ConstantOn C v ∧ ∀ x, f x = u x + v x := by
  classical
  constructor
  · intro h
    have common : ∃ t, ∀ x, B x → C x → f x = t := by
      by_cases existsPoint : ∃ x, B x ∧ C x
      · obtain ⟨y, hy⟩ := existsPoint
        exact ⟨f y, fun x a b => h x y ⟨a,b⟩ hy⟩
      · exact ⟨0,fun x a b => False.elim (existsPoint ⟨x,a,b⟩)⟩
    obtain ⟨t, ht⟩ := common
    let u := fun x => if B x then t else f x
    have agree (x : α) (hx : C x) : f x = u x := by
      unfold u
      split
      · exact ht x (by assumption) hx
      · rfl
    refine ⟨u, fun x => f x - u x, ?_, ?_, fun x => by dsimp only; omega⟩
    · intro x y hx hy
      simp [u, hx, hy]
    · intro x y hx hy
      dsimp only
      rw [agree x hx, agree y hy]
      omega
  · rintro ⟨u,v,hu,hv,add⟩ x y ⟨bx,cx⟩ ⟨by',cy⟩
    rw [add x, add y, hu x y bx by', hv x y cx cy]

end LatticeFiltration.OneBlock
