import LatticeFiltration.Sieve.Arithmetic

/-!
Select just the first prime that strikes a composite.
All graph relations in this module omit the hub. The walk restores it.
-/
namespace Sieve.Prune
open DivisibilityWalk.Finite

def Least (p n : Nat) : Prop :=
  Prime p ∧ p ∣ n ∧ ∀ q, Prime q → q ∣ n → p ≤ q

theorem least_exists (n : Nat) (hn : 1 < n) : ∃ p, Least p n := by
  have aux : ∀ a, Prime a → a ∣ n → ∃ p, Least p n := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro ha ad
      by_cases good : ∀ q, Prime q → q ∣ n → a ≤ q
      · exact ⟨a, ha, ad, good⟩
      apply Classical.byContradiction
      intro contra
      apply good
      intro q hq qd
      apply Nat.le_of_not_gt
      intro lt
      exact contra (ih q lt hq qd)
  obtain ⟨q,hq,d⟩ := primeDivisor n hn
  exact aux q hq d

/-- On 0 and 1 we use the identity. -/
noncomputable def root (n : Nat) : Nat :=
  if h : 1 < n then Classical.choose (least_exists n h) else n

theorem spec {n : Nat} (h : 1 < n) : Least (root n) n := by
  rw [root, dite_eq_left h]
  exact Classical.choose_spec (least_exists n h)

theorem least_iff {p n : Nat} (h : 1 < n) : Least p n ↔ root n = p := by
  have m := spec h
  constructor
  · intro l
    exact Nat.le_antisymm (m.2.2 _ l.1 l.2.1) (l.2.2 _ m.1 m.2.1)
  · rintro rfl; exact m

theorem fixed {p : Nat} (hp : Prime p) : root p = p :=
  let m := spec hp.1
  prime_dvd m.1 hp m.2.1

theorem prime_iff {n : Nat} (hn : 1 < n) : root n = n ↔ Prime n := by
  refine ⟨fun h => ?_, fixed⟩
  have a := (spec hn).1
  rwa [h] at a

theorem idem (n : Nat) : root (root n) = root n := by
  by_cases hn : 1 < n
  · exact fixed (spec hn).1
  · have e : root n = n := by rw [root,dite_eq_right hn]
    rw [e,e]

theorem min_div {n q : Nat} (h : 1 < n) (hq : 1 < q) (d : q ∣ n) :
    root n ≤ q := by
  obtain ⟨p,hp,pd⟩ := primeDivisor q hq
  exact Nat.le_trans ((spec h).2.2 p hp (Nat.dvd_trans pd d))
    (Nat.le_of_dvd (by omega) pd)

theorem mul_lt {p j : Nat} (hp : 1 < p) (hj : 1 < j) : p < p*j := by
  have := Nat.mul_le_mul_left p (show 2 ≤ j by omega)
  omega

theorem composite {p j : Nat} (hp : 1 < p) (hj : 1 < j) :
    ¬ Prime (p*j) := by
  intro h
  have := h.2 p (Nat.dvd_mul_right _ _)
  have := mul_lt hp hj
  omega

theorem square_le {n : Nat} (h : 1 < n) (hc : ¬ Prime n) :
    root n * root n ≤ n := by
  obtain ⟨p,j,hp,le,rfl⟩ := smallFactor h hc
  have l := (spec h).2.2 _ hp (Nat.dvd_mul_right _ _)
  exact Nat.mul_le_mul l (Nat.le_trans l le)

theorem square {p : Nat} (hp : Prime p) : root (p*p) = p := by
  have lt := mul_lt hp.1 hp.1
  have m := spec (show 1 < p*p by have := hp.1; omega)
  rcases prime_mul m.1 m.2.1 with h|h <;> exact prime_dvd m.1 hp h

/-- Test the cofactor against the earlier primes, with all positions
    measured in the original row of multiples. -/
theorem first_strike {p j : Nat} (hp : Prime p) (hj : 0 < j) :
    root (p*j) = p ↔ ∀ q, Prime q → q < p → ¬ q ∣ j := by
  have pp := hp.1
  have pn : p ≤ p*j := by
    have := Nat.mul_le_mul_left p hj
    simpa using this
  have hn : 1 < p*j := by omega
  rw [← least_iff hn]
  constructor
  · intro m q hq lt d
    have := m.2.2 q hq (Nat.dvd_mul_left_of_dvd d p)
    omega
  intro pass
  refine ⟨hp,Nat.dvd_mul_right _ _,?_⟩
  intro q hq d
  rcases prime_mul hq d with a|a
  · exact Nat.le_of_eq (prime_dvd hq hp a).symm
  · exact Nat.le_of_not_gt (fun lt => pass q hq lt a)

def Strike (p n : Nat) : Prop := 1 < n ∧ root n = p ∧ p ≠ n

def Keep (x y : Nat) : Prop := Strike x y ∨ Strike y x

theorem strike_iff {p n : Nat} (hn : 1 < n) :
    Strike p n ↔ ¬ Prime n ∧ root n = p := by
  unfold Strike
  rw [← prime_iff hn]
  grind

theorem strike_info {p n : Nat} (s : Strike p n) :
    Prime p ∧ ¬ Prime n ∧ p ∣ n ∧ p*p ≤ n ∧ p < n := by
  rcases s with ⟨hn,rfl,ne⟩
  have m := spec hn
  have c := mt (prime_iff hn).mpr ne
  have lt := Nat.le_of_dvd (show 0 < n by omega) m.2.1
  exact ⟨m.1,c,m.2.1,square_le hn c,by omega⟩

theorem unique_strike {n : Nat} (hn : 1 < n) (hc : ¬ Prime n) :
    Strike (root n) n ∧ ∀ p, Strike p n → p = root n :=
  ⟨(strike_iff hn).mpr ⟨hc,rfl⟩,fun _ h => h.2.1.symm⟩

theorem keep_symm {x y : Nat} : Keep x y ↔ Keep y x := or_comm

theorem subset {x y : Nat} (k : Keep x y) : adj x y = 1 := by
  rcases k with h|h
  · rw [adj,ite_eq_left ⟨h.2.2,Or.inl (strike_info h).2.2.1⟩]
  · rw [adj,ite_eq_left ⟨Ne.symm h.2.2,Or.inr (strike_info h).2.2.1⟩]

theorem prime_row {p y : Nat} (hp : Prime p) (k : Keep p y) : p*p ≤ y := by
  rcases k with h|h
  · exact (strike_info h).2.2.2.1
  · exact ((strike_info h).2.1 hp).elim

theorem anchor {p : Nat} (hp : Prime p) : Keep p (p*p) :=
  Or.inl ⟨Nat.lt_trans hp.1 (mul_lt hp.1 hp.1),square hp,Nat.ne_of_lt (mul_lt hp.1 hp.1)⟩

end Sieve.Prune
