import LatticeFiltration.Sieve.Holding
import LatticeFiltration.Sieve.Loads

/-! Prime row sizes, and the change in collision moments with the row order.
    Integer flow calculations and finite sums use the original graph model. -/
namespace Sieve.Prune
open DivisibilityWalk.Finite
open Classical

theorem hub_count {N : Nat} (h : 0 < N) : count N 1 = N-1 := by
  have t : off 1 = adj 1 := by funext i; simp [off]
  rw [count,t,degree_formula (by decide) h,hub _ h]

theorem root_count {p N : Nat} (hp : Prime p) (b : p ≤ N) :
    count N p = S N (fun i => mark (root i) p) := by
  have pp := hp.1
  have eq : S N (fun i => off p i + mark i p) =
      S N (fun i => mark i 1 + mark (root i) p) := by
    apply S_congr
    intro i hi _
    by_cases h : i = 1
    · subst i; simp [root,off,adj,mark,show p ≠ 1 by omega,show 1 ≠ p by omega]
    by_cases e : i = p
    · subst i; simp [off,adj,mark,fixed hp,show p ≠ 1 by omega]
    by_cases f : root i = p
    · have k : Keep p i := Or.inl ⟨by omega,f,Ne.symm e⟩
      simp [off,k,subset k,mark,e,h,f]
    have no : ¬ Keep p i := by
      rintro (a|a)
      · exact f a.2.1
      · exact (strike_info a).2.1 hp
    simp [off,no,mark,h,e,f,show p ≠ 1 by omega]
  rw [split,split,sumMark,sumMark,ite_eq_left (by omega),ite_eq_left (by omega)] at eq
  unfold count
  omega

/-- Each composite contributes just two edge ends, and each p sees
    exactly its assigned composites plus the hub. -/
theorem counted {N i : Nat} (hi : 0 < i) (bi : i ≤ N) :
    count N i = if i = 1 then N-1 else
        if Prime i then S N (fun j => mark (root j) i) else 2 := by
  split
  next h => subst i; exact hub_count bi
  split
  next hp => exact root_count hp bi
  next hc => exact composite_two (by omega) bi hc

/-- We can deliberately realize a truncated zeta law. Take any common
    multiple K of 1,...,N. Waiting is needed for this construction. -/
theorem reciprocal_flow {N K : Nat} (b : N ≤ K)
    (divides : ∀ i, 0 < i → i ≤ N → i ∣ K) :
    let m := fun i => 2 * (K/i)
    Fits N m ∧ ∀ i, 0 < i → i ≤ N →
       i * S N (held N m i) = 2*K ∧ i * S N (fun j => held N m j i) = 2*K := by
  intro m
  have fits : Fits N m := by
    intro x h bx
    have low := floor_fits N x h bx
    exact Nat.le_trans low (Nat.mul_le_mul_left _ (Nat.div_le_div_right b))
  refine ⟨fits,?_⟩
  intro i hi bi
  obtain ⟨a,c⟩ := balanced fits hi bi
  rw [a,c]
  have z : i * m i = 2*K := by
    unfold m
    rw [← Nat.mul_assoc,Nat.mul_comm i 2,Nat.mul_assoc,Nat.mul_div_cancel' (divides _ hi bi)]
  exact ⟨z,z⟩

def Desc (L : Nat) (v : Nat → Nat) :=
  ∀ i j, 0 < i → i ≤ j → j ≤ L → v j ≤ v i

def PrefixLE (L : Nat) (u v : Nat → Nat) :=
  ∀ i, i ≤ L → S i u ≤ S i v

def moment (L k : Nat) (u : Nat → Nat) := S L (fun i => (u i)^k)

/-- The fully pruned degree sum for an arbitrary function on degrees.
    The hub contributes once. The prime rows count the integers by least
    prime, including the prime itself. Every composite contributes f 2. -/
theorem pruned_sum {N : Nat} (h : 0 < N) (f : Nat → Nat) :
    S N (fun i => f (count N i)) =
      f (N-1) +
      S N (fun p => if Prime p then f (S N (fun j => mark (root j) p)) else 0) +
      f 2 * (N-1 - S N (fun i => flag (Prime i))) := by
  let c := fun i => flag (1 < i ∧ ¬ Prime i)
  have no : ¬ Prime 1 := fun hp => (Nat.lt_irrefl 1) hp.1
  have one : S N (fun _ => 1) = N := by
    clear h
    induction N <;> simp_all [S]
  have hub : S N (fun i => mark i 1) = 1 := by
    rw [sumMark,ite_eq_left (by omega)]
  have total : S N (fun _ => 1) =
      S N (fun i => mark i 1 + flag (Prime i) + c i) := by
    apply S_congr
    intro i hi _
    by_cases e : i = 1
    · subst i; simp [c,mark,flag,no]
    have gt : 1 < i := by omega
    by_cases hp : Prime i <;> simp [c,mark,flag,e,gt,hp]
  rw [one,split,split,hub] at total
  have nc : S N c = N-1 - S N (fun i => flag (Prime i)) := by omega
  have eq : S N (fun i => f (count N i)) = S N (fun i =>
      f (N-1) * mark i 1 +
      (if Prime i then f (S N (fun j => mark (root j) i)) else 0) +
      f 2 * c i) := by
    apply S_congr
    intro i hi bi
    rw [counted hi bi]
    by_cases e : i = 1
    · subst i; simp [c,mark,flag,no]
    have gt : 1 < i := by omega
    by_cases hp : Prime i <;> simp [c,mark,flag,e,gt,hp]
  rw [eq,split,split,scale,scale,hub,nc,Nat.mul_one]

/-- Numerator of the finite power sum before division by N^k. -/
theorem pruned_moment {N : Nat} (h : 0 < N) (k : Nat) :
    moment N k (count N) =
      (N-1)^k +
      S N (fun p => if Prime p then (S N (fun j => mark (root j) p))^k else 0) +
      2^k * (N-1 - S N (fun i => flag (Prime i))) :=
  pruned_sum h (fun d => d^k)

/-- Passage from prefix domination of two descending degree lists
    to domination of every positive integral power sum. -/
theorem power_sum {u v : Nat → Nat} {L : Nat}
    (hu : Desc L u) (hv : Desc L v) (p : PrefixLE L u v) (k : Nat) :
    ∀ i, i ≤ L → moment i k u ≤ moment i k v := by
  induction k with
  | zero => intro i _; simp [moment]
  | succ k ih =>
    intro i b
    have a := weighted_prefix (N:=i) (w:=u)
      (f:=fun t => (u t)^k) (g:=fun t => (v t)^k)
      (fun j l => ih j (by omega)) (fun s t h g z => hu s t h g (by omega))
    have c := weighted_prefix (N:=i) (w:=fun t => (v t)^k) (f:=u) (g:=v)
      (fun j l => p j (by omega))
      (fun s t h g z => Nat.pow_le_pow_left (hv s t h g (by omega)) k)
    have eq : (fun t => u t * (v t)^k) = (fun t => (v t)^k * u t) :=
      funext (fun _ => Nat.mul_comm _ _)
    rw [eq] at a
    apply Nat.le_trans _ c
    simpa only [moment,Nat.pow_succ,Nat.mul_comm] using a

/-- Keep all coordinates from 3 on and redistribute the first two. -/
def moved (v : Nat → Nat) (m i : Nat) :=
  if i = 1 then m else if i = 2 then v 1 + v 2 - m else v i

theorem same_tail {v : Nat → Nat} {m : Nat} (b : m ≤ v 1) :
    ∀ i, 2 ≤ i → S i (moved v m) = S i v := by
  intro i h
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h2 : i = 1
    · subst i; simp [S,moved]; omega
    rw [S,S,ih (by omega)]
    simp [moved,show i ≠ 0 by omega,h2]

theorem moved_desc {v : Nat → Nat} {m L : Nat}
    (d : Desc L v) (b : m ≤ v 1) (a : v 1 + v 2 ≤ 2*m) :
    Desc L (moved v m) := by
  intro i j hi ij bj
  have u := d i j hi ij bj
  by_cases t : j ≤ 2
  · have j2 : j = 1 ∨ j = 2 := by omega
    have i2 : i = 1 ∨ i = 2 := by omega
    rcases j2 with rfl|rfl <;> rcases i2 with rfl|rfl <;> simp [moved] <;> omega
  have u2 := d 2 j (by omega) (by omega) bj
  unfold moved
  rw [ite_eq_right (by omega : j ≠ 1),ite_eq_right (by omega : j ≠ 2)]
  split
  · omega
  split <;> omega

theorem cap_moment {u v : Nat → Nat} {m L : Nat}
    (hu : Desc L u) (hv : Desc L v) (p : PrefixLE L u v)
    (cap : u 1 ≤ m) (b : m ≤ v 1) (a : v 1 + v 2 ≤ 2*m) (k : Nat) :
    moment L k u ≤ moment L k (moved v m) := by
  refine power_sum hu (moved_desc hv b a) ?_ k L (Nat.le_refl _)
  intro i h
  by_cases top : 2 ≤ i
  · rw [same_tail b i top]
    exact p i h
  have t : i = 0 ∨ i = 1 := by omega
  rcases t with rfl|rfl <;> simp [S,moved,cap]

/-- Two event certificates. Compare fractions by cross multiplication.
    A candidate event has numerator A and complement B. -/
theorem small_case {A B A' T : Nat} (left : A ≤ A') (tot : T ≤ A+B) :
    A*T ≤ A'*(A+B) :=
  Nat.le_trans (Nat.mul_le_mul_left _ tot) (Nat.mul_le_mul_right _ left)

theorem large_case {A B A' T : Nat} (left : A ≤ A') (rest : T ≤ A'+B) :
    A*T ≤ A'*(A+B) := by
  have h := Nat.mul_le_mul_left A rest
  rw [Nat.mul_add,Nat.mul_comm A A'] at h
  rw [Nat.mul_add]
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right B left) _)

theorem moment_step {v : Nat → Nat} {m r : Nat} (h : m ≤ r) (k : Nat) :
    ∀ L, 2 ≤ L → moment L k (moved v r) + m^k ≤ moment L k (moved v m) + r^k := by
  intro L l
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases b : L = 1
    · subst L
      have u := Nat.pow_le_pow_left (Nat.sub_le_sub_left h (v 1 + v 2)) k
      simp only [moment,S,moved]
      simp
      omega
    have := ih (by omega)
    unfold moment at *
    rw [S,S]
    have eq : moved v r (L+1) = moved v m (L+1) := by
      simp [moved,b,show L ≠ 0 by omega]
    rw [eq]
    omega

/-- If the competing maximum is below the proposed cutoff, compare
    an event with at least the candidate's numerator. -/
theorem low_certificate {u v : Nat → Nat} {m L k F A B A' : Nat}
    (hu : Desc L u) (hv : Desc L v) (p : PrefixLE L u v)
    (cap : u 1 ≤ m) (b : m ≤ v 1) (a : v 1 + v 2 ≤ 2*m)
    (size : F + moment L k (moved v m) = A+B)
    (event : A ≤ A') :
    A*(F + moment L k u) ≤ A'*(A+B) := by
  have t := cap_moment hu hv p cap b a k
  exact small_case event (by omega)

/-- Above the proposed cutoff the chosen event includes the largest row.
    The rest of the numerator cannot decrease. -/
theorem high_certificate {u v : Nat → Nat} {m L k F A B A' : Nat}
    (hu : Desc L u) (hv : Desc L v) (p : PrefixLE L u v)
    (l : 2 ≤ L) (big : m ≤ u 1) (a : v 1 + v 2 ≤ 2*m)
    (size : F + moment L k (moved v m) = A+B)
    (event : A + (u 1)^k ≤ A' + m^k) :
    A*(F + moment L k u) ≤ A'*(A+B) := by
  have b : u 1 ≤ v 1 := by simpa [S] using p 1 (by omega)
  have t := cap_moment hu hv p (Nat.le_refl _) b (by omega) k
  have d := moment_step (v:=v) big k L l
  have e := Nat.pow_le_pow_left big k
  exact large_case (by omega) (by omega)

end Sieve.Prune
