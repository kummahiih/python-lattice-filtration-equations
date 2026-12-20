import LatticeFiltration.Sieve.Collision

/-! Claim the multiples of all primes through t, deleting the subsequent
    incidences of each claimed target. Do not remove any hub edge. -/
namespace Sieve.Prune
open DivisibilityWalk.Finite
open Classical

def RowAt (t i n : Nat) :=
  1 < i ∧ i < n ∧ i ∣ n ∧ ∀ q, Prime q → q ≤ t → q < i → ¬ q ∣ n

def Residual (t n : Nat) := ∀ q, Prime q → q ≤ t → ¬ q ∣ n

/-- The arithmetic used to split each surviving row into its index and cofactor. -/
theorem residual_product {t i j : Nat} :
    Residual t (i*j) ↔ Residual t i ∧ Residual t j := by
  constructor
  · intro h
    exact ⟨fun q hp b d => h q hp b (Nat.dvd_mul_right_of_dvd d j),
           fun q hp b d => h q hp b (Nat.dvd_mul_left_of_dvd d i)⟩
  rintro ⟨a,b⟩ q hp le d
  exact (prime_mul hp d).elim (a q hp le) (b q hp le)

/-- One coordinate of the stage projector. The cutoff is a prime value,
    truncated just before the row index. Multipliers start at two. -/
theorem cofactor {t i j : Nat} (hi : 1 < i) :
    RowAt t i (i*j) ↔
      Residual (min t (i-1)) i ∧ 1 < j ∧ Residual (min t (i-1)) j := by
  have eq : RowAt t i (i*j) ↔ 1 < j ∧ Residual (min t (i-1)) (i*j) := by
    constructor
    · rintro ⟨_,lt,_,pass⟩
      have h : 1 < j := by
        apply Nat.lt_of_not_ge
        intro h
        have := Nat.mul_le_mul_left i (show j ≤ 1 by omega)
        rw [Nat.mul_one] at this
        omega
      exact ⟨h,fun q hp b => pass q hp (by omega) (by omega)⟩
    rintro ⟨hj,pass⟩
    exact ⟨hi,mul_lt hi hj,Nat.dvd_mul_right _ _,fun q hp b lt => pass q hp (by omega)⟩
  rw [eq,residual_product]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

/-- Count the actual outgoing targets by induction on the cutoff.
    Incrementing N changes the cofactor range exactly at a multiple. -/
theorem outgoing {t i : Nat} (hi : 1 < i) (N : Nat) :
    S N (fun n => flag (RowAt t i n)) =
      flag (Residual (min t (i-1)) i) *
        S (N/i) (fun j => flag (1 < j ∧ Residual (min t (i-1)) j)) := by
  induction N with
  | zero => simp [S]
  | succ N ih =>
    rw [S, ih, Nat.succ_div]
    by_cases h : i ∣ N+1
    · have hq : (N+1)/i = N/i+1 := by rw [Nat.succ_div]; simp [h]
      have m : N+1 = i*(N/i+1) := by rw [← hq, Nat.mul_div_cancel' h]
      have u : RowAt t i (N+1) ↔
          Residual (min t (i-1)) i ∧ 1 < N/i+1 ∧ Residual (min t (i-1)) (N/i+1) :=
        m.symm ▸ cofactor (t:=t) (j:=N/i+1) hi
      simp only [h, ite_true, S, Nat.mul_add,u]
      unfold flag
      split <;> simp_all
    have no : ¬ RowAt t i (N+1) := fun r => h r.2.2.1
    simp [h,flag,no]

theorem row_cases {t i n : Nat} :
    RowAt t i n ↔ 1 < i ∧ i < n ∧ i ∣ n ∧
      (if i ≤ t then root n = i else Residual t n) := by
  constructor
  · rintro ⟨hi,lt,d,z⟩
    refine ⟨hi,lt,d,?_⟩
    split
    next it =>
      have hn : 1 < n := by omega
      have a := min_div hn hi d
      have h := spec hn
      exact Nat.le_antisymm a (Nat.le_of_not_gt (fun b => z _ h.1 (by omega) b h.2.1))
    next it => exact fun q hp qt => z q hp qt (by omega)
  rintro ⟨hi,lt,d,h⟩
  refine ⟨hi,lt,d,?_⟩
  intro q hq qt l dv
  split at h
  · have := (spec (by omega : 1 < n)).2.2 _ hq dv
    omega
  · exact h _ hq qt dv

theorem surviving {i n : Nat} (h : Strike i n) (t : Nat) : RowAt t i n := by
  obtain ⟨p,_,d,_,lt⟩ := strike_info h
  refine ⟨p.1,lt,d,?_⟩
  intro q hq _ l a
  have v := (spec h.1).2.2 _ hq a
  rw [h.2.1] at v
  omega

theorem sieve_at_every_stage {n : Nat} (hn : 1 < n) (t : Nat) :
    (¬ ∃ i, RowAt t i n) ↔ Prime n := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro hc
    exact no ⟨_,surviving (unique_strike hn hc).1 t⟩
  rintro hp ⟨i,hi,lt,d,_⟩
  have := hp.2 i d
  omega

theorem completed {t i n : Nat} (b : n ≤ t) : RowAt t i n ↔ Strike i n := by
  refine ⟨?_,fun h => surviving h _⟩
  intro h
  obtain ⟨hi,l,_,r⟩ := row_cases.mp h
  rw [ite_eq_left (show i ≤ t by omega)] at r
  exact ⟨by omega,r,by omega⟩

theorem first_only {i n : Nat} (hi : 1 < i) (l : i < n) (d : i ∣ n) :
    RowAt 2 i n ↔ i = 2 ∨ ¬ 2 ∣ n := by
  constructor
  · rintro ⟨_,_,_,h⟩
    by_cases e : i = 2
    · exact Or.inl e
    have p : Prime 2 := by
      refine ⟨by decide,?_⟩
      intro j a
      have u := Nat.le_of_dvd (by decide : 0 < 2) a
      have v := Nat.pos_of_dvd_of_pos a (by decide)
      omega
    exact Or.inr (h 2 p (by decide) (by omega))
  intro e
  refine ⟨hi,l,d,?_⟩
  intro q hq qt lt
  have pp := hq.1
  have eq : q = 2 := by omega
  rw [eq]
  exact e.resolve_left (by omega)

def EdgeAt (t i j : Nat) :=
  (i = 1 ∧ 1 < j) ∨ (j = 1 ∧ 1 < i) ∨ RowAt t i j ∨ RowAt t j i
noncomputable def edgeNum (t i j : Nat) := flag (EdgeAt t i j)
noncomputable def degreeAt (t N i : Nat) := S N (edgeNum t i)

theorem sub_stage {t u : Nat} (le : t ≤ u) (i j : Nat) :
    EdgeAt u i j → EdgeAt t i j := by
  have sub : ∀ a b, RowAt u a b → RowAt t a b := by
    rintro a b ⟨x,l,d,h⟩
    exact ⟨x,l,d,fun q hp qt => h q hp (by omega)⟩
  exact fun h => h.imp_right (fun k => k.imp_right (fun z => z.imp (sub _ _) (sub _ _)))

theorem moment_chain {t u : Nat} (le : t ≤ u) (N k : Nat) :
    moment N k (degreeAt u N) ≤ moment N k (degreeAt t N) := by
  apply mono
  intro i _ _
  apply Nat.pow_le_pow_left
  apply mono
  intro j _ _
  have := sub_stage le i j
  unfold edgeNum flag
  split <;> split <;> first | omega | contradiction | grind

theorem uncut {i j : Nat} (hi : 0 < i) (hj : 0 < j) : edgeNum 0 i j = adj i j := by
  have ord : ∀ a b, 0 < a → 0 < b → a ≠ b → a ∣ b → a < b := by
    intro a b _ hb ne d
    have := Nat.le_of_dvd hb d
    omega
  have no : ∀ q, Prime q → q ≤ 0 → False := by
    intro q h b
    have := h.1
    omega
  have iff : EdgeAt 0 i j ↔ i ≠ j ∧ (i ∣ j ∨ j ∣ i) := by
    constructor
    · rintro (⟨rfl,l⟩|⟨rfl,l⟩|⟨_,l,d,_⟩|⟨_,l,d,_⟩)
      · exact ⟨by omega,Or.inl (Nat.one_dvd _)⟩
      · exact ⟨by omega,Or.inr (Nat.one_dvd _)⟩
      · exact ⟨by omega,Or.inl d⟩
      · exact ⟨by omega,Or.inr d⟩
    rintro ⟨ne,d|d⟩
    · have lt := ord _ _ hi hj ne d
      by_cases a : i = 1
      · exact Or.inl ⟨a,by omega⟩
      exact Or.inr (Or.inr (Or.inl ⟨by omega,lt,d,fun q hp l => (no q hp l).elim⟩))
    have lt := ord _ _ hj hi (Ne.symm ne) d
    by_cases a : j = 1
    · exact Or.inr (Or.inl ⟨a,by omega⟩)
    exact Or.inr (Or.inr (Or.inr ⟨by omega,lt,d,fun q hp l => (no q hp l).elim⟩))
  simp only [edgeNum,flag,iff,adj]

theorem final_edges {t i j : Nat} (hi : 0 < i) (hj : 0 < j)
    (it : i ≤ t) (jt : j ≤ t) : edgeNum t i j = off i j := by
  simp only [edgeNum,flag,EdgeAt,completed it,completed jt]
  by_cases a : i = 1
  · subst i
    have no : ¬ Strike 1 j := fun z => by have := (strike_info z).1.1; omega
    have no' : ¬ Strike j 1 := fun z => by have := z.1; omega
    simp [off,adj,no,no']
    <;> split <;> split <;> omega
  by_cases b : j = 1
  · subst j
    have no : ¬ Strike 1 i := fun z => by have := (strike_info z).1.1; omega
    have no' : ¬ Strike i 1 := fun z => by have := z.1; omega
    simp [off,adj,no,no',a]
    omega
  by_cases u : Keep i j
  · have h := subset u
    unfold Keep at u
    simp [off,Keep,u,a,b,h]
  unfold Keep at u
  simp [off,Keep,u,a,b]

end Sieve.Prune
