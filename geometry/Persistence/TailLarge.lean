import Persistence.TailRatio

/-!
CCXXX §7. The bounds for all m ≥ 3 and for m = 2 at odd primes.
After clearing integer powers the geometric decay absorbs both the
number of choices of generators and the normalization by p^h.
-/
noncomputable section
namespace Persistence.Payment.Tail
open Finset
variable {p t H h k r m a : ℕ}

theorem decay_power {x : ℝ} (hx : 0 ≤ x) (le : k*t ≤ H*r) :
    (decay x k r)^H ≤ ((1+x)^H / 2^t)^k := by
  unfold decay
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm k H, mul_comm t k, mul_comm r H]
  gcongr
  norm_num

private theorem two (hp : 1 ≤ p) : (p:ℝ) ≤ 2^(p-1) := by
  have t := Nat.lt_two_pow_self (n := p-1)
  exact_mod_cast (show p ≤ 2^(p-1) by omega)

private theorem extract (hp : 2 ≤ p) (ht : 1 ≤ t) (lt : t < H)
    (le : k*t ≤ H*r) (size : 5*H*(m+(p-1)*H^2) ≤ a*k)
    (cost : (ratio p t H)^5 ≤ 1/2^a) :
    (p:ℝ)^(H*(t+1)) * decay (q p t H) k r ≤ 1 / 2^m := by
  have hx := q_nonneg (t := t) (h := H) hp
  have pos : 0 ≤ decay (q p t H) k r := by unfold decay; positivity
  have rr : 0 ≤ ratio p t H := by unfold ratio; positivity
  have dec : decay (q p t H) k r ≤ 1 / 2^(m+(p-1)*H^2) := by
    apply le_of_pow_le_pow_left₀ (n := H*5) (by omega) (by positivity)
    calc
      _ = ((decay (q p t H) k r)^H)^5 := pow_mul _ _ _
      _ ≤ ((ratio p t H)^k)^5 := pow_le_pow_left₀ (by positivity) (decay_power hx le) _
      _ = ((ratio p t H)^5)^k := by rw [← pow_mul, mul_comm k, pow_mul]
      _ ≤ ((1:ℝ) / 2^a)^k := pow_le_pow_left₀ (by positivity) cost _
      _ ≤ _ := by
        rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, ← pow_mul,
          mul_comm (m+_), mul_comm H]
        gcongr
        norm_num
  have fac : (p:ℝ)^(H*(t+1)) ≤ 2^((p-1)*H^2) := by
    rw [pow_mul (2:ℝ), sq]
    have := two (show 1 ≤ p by omega)
    exact (pow_le_pow_left₀ (by positivity) this _).trans (pow_le_pow_right₀
      (one_le_pow₀ (by norm_num)) (Nat.mul_le_mul_left H lt))
  calc
    _ ≤ (2:ℝ)^((p-1)*H^2) * (1 / 2^(m+(p-1)*H^2)) := by gcongr
    _ = _ := by rw [pow_add]; field_simp

private theorem exp_size (hm : 3 ≤ m) :
    5*(m+1)*(m+(m+1)^2) ≤ 6*4^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 4]
    nlinarith [Nat.zero_le (m^3),Nat.zero_le (m^2)]

private theorem magnitude (hm : 3 ≤ m) (hp : 2 ≤ p) (scale : 2*p^(2*m) ≤ k) :
    5*(m+1)*(m+(p-1)*(m+1)^2) ≤ 3*k := by
  have pos : 1 ≤ p-1 := by omega
  have factor : 4*(p-1) ≤ p^2 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [show 2+a-1 = 1+a by omega]
    nlinarith
  calc
    _ ≤ 5*(m+1)*((p-1)*m+(p-1)*(m+1)^2) := by
      gcongr
      exact Nat.le_mul_of_pos_left _ pos
    _ = (5*(m+1)*(m+(m+1)^2))*(p-1) := by ring
    _ ≤ 6*4^m*(p-1)^m := by
      exact Nat.mul_le_mul (exp_size hm) (le_self_pow₀ pos (by omega))
    _ = 6*(4*(p-1))^m := by rw [mul_pow,mul_assoc]
    _ ≤ 6*(p^2)^m := by gcongr
    _ ≤ _ := by rw [← pow_mul]; omega

private theorem odd_size (hp : 3 ≤ p) (scale : 2*p^4 ≤ k) :
    5*3*(2+(p-1)*3^2) ≤ 2*k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 3+a-1 = 2+a by omega]
  nlinarith [Nat.zero_le (a^2),Nat.zero_le (a^3),Nat.zero_le (a^4)]

theorem many (hm : 2 ≤ m) (hp : 2 ≤ p) (alt : m = 2 → 3 ≤ p) (hi : m < h)
    (scale : 2*p^(2*m) ≤ k) (R : ℕ → ℕ)
    (cut : ∀ t, 1 ≤ t → t ≤ m → 5*t < R t ∧ k*t ≤ (m+1)*R t) :
    ∑ t ∈ Icc 1 m, term p k t (m+1) h (R t) < 4/5 := by
  have elem (t : ℕ) (mem : t ∈ Icc 1 m) :
      term p k t (m+1) h (R t) ≤ 1/2^m := by
    obtain ⟨ht,lt⟩ := mem_Icc.mp mem
    obtain ⟨big,le⟩ := cut t ht lt
    apply (transfer hp ht (Nat.lt_succ_of_le lt) hi big).trans
    rcases hm.eq_or_lt with he|hl
    · subst m
      have hp3 := alt rfl
      exact extract hp ht (Nat.lt_succ_of_le lt) le (odd_size hp3 scale)
        (medium hp3 ht (by omega))
    exact extract hp ht (Nat.lt_succ_of_le lt) le (magnitude hl hp scale)
      (large hp ht (by omega) (by omega))
  calc
    _ ≤ ∑ _t ∈ Icc 1 m, (1:ℝ)/2^m := sum_le_sum elem
    _ = (m:ℝ)/2^m := by simp [Nat.card_Icc,div_eq_mul_inv]
    _ ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      calc
        _ ≤ (2:ℝ)^(m-1) * 2 := by gcongr; exact two (by omega)
        _ = _ := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    _ < _ := by norm_num

end Persistence.Payment.Tail
