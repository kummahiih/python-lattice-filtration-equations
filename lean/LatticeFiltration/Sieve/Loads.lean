import LatticeFiltration.Sieve.Prune

/-! Initial unions maximize the number of composites that k rows
    can see. All cardinalities are finite sums of indicators. -/
namespace Sieve.Prune
open DivisibilityWalk.Finite
open Classical

def Covers (T : List Nat) (n : Nat) := ∃ p ∈ T, p < n ∧ p ∣ n
def Clear (T : List Nat) (j : Nat) := 1 < j ∧ ∀ q ∈ T, ¬ q ∣ j
noncomputable def flag (h : Prop) : Nat := if h then 1 else 0
noncomputable def size (N : Nat) (T : List Nat) :=
  S N (fun n => flag (Covers T n))
noncomputable def assignedCount (N : Nat) (f : Nat → Nat) (T : List Nat) :=
  S N (fun n => flag (1 < n ∧ ¬ Prime n ∧ f n ∈ T))

def Primes (T : List Nat) := ∀ p ∈ T, Prime p

theorem cover_congr {T U : List Nat} (h : ∀ i, i ∈ T ↔ i ∈ U) (N : Nat) :
    size N T = size N U := by
  apply S_congr
  intro i _ _
  simp only [Covers,h]

theorem fresh {T : List Nat} {p j : Nat} (t : Primes T) (hp : Prime p)
    (out : p ∉ T) (hj : 1 < j) : ¬ Covers T (p*j) ↔ Clear T j := by
  constructor
  · intro no
    refine ⟨hj,?_⟩
    intro q hq qd
    have le := Nat.le_of_dvd (by omega : 0 < j) qd
    have lt := mul_lt hj hp.1
    rw [Nat.mul_comm] at lt
    exact no ⟨q,hq,by omega,Nat.dvd_mul_left_of_dvd qd p⟩
  rintro h ⟨q,hq,_,d⟩
  rcases prime_mul (t q hq) d with a|a
  · exact out ((prime_dvd (t q hq) hp a) ▸ hq)
  exact h.2 _ hq a

theorem marginal {T : List Nat} {p : Nat} (t : Primes T) (hp : Prime p)
    (out : p ∉ T) (N : Nat) :
    size N (p::T) = size N T + S (N/p) (fun j => flag (Clear T j)) := by
  have pp := hp.1
  let f (n j : Nat) := flag (Clear T j) * mark n (p*j)
  have e : size N (p::T) =
      S N (fun n => flag (Covers T n) + S (N/p) (f n)) := by
    apply S_congr
    intro n hn bn
    have m : Covers (p::T) n ↔ (p < n ∧ p ∣ n) ∨ Covers T n := by
      simp [Covers,or_and_right,exists_or]
    by_cases d : p ∣ n
    · obtain ⟨j,rfl⟩ := d
      have jp : 0 < j := Nat.pos_of_mul_pos_left hn
      have bj : j ≤ N/p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
        (by rw [Nat.mul_comm]; exact bn)
      have v : S (N/p) (f (p*j)) = S (N/p) (fun i => flag (Clear T j) * mark i j) := by
        apply S_congr
        intro i _ _
        by_cases h : i = j
        · subst i; simp [f,mark]
        have ne : p*j ≠ p*i := fun z => h (Nat.eq_of_mul_eq_mul_left (by omega) z.symm)
        simp [f,mark,h,ne]
      rw [v,scale,sumMark,ite_eq_left ⟨jp,bj⟩,Nat.mul_one]
      by_cases h : 1 < j
      · have cv : Covers (p::T) (p*j) :=
          m.mpr (Or.inl ⟨mul_lt pp h,Nat.dvd_mul_right _ _⟩)
        by_cases g : Covers T (p*j)
        · have u : ¬ Clear T j := fun z => (fresh t hp out h).mpr z g
          simp [flag,cv,g,u]
        have u := (fresh t hp out h).mp g
        simp [flag,cv,g,u]
      have z : j = 1 := by omega
      rw [m,z,Nat.mul_one]
      simp [Clear,flag]
    have v : S (N/p) (f n) = S (N/p) (fun _ => 0) := by
      apply S_congr
      intro i _ _
      have ne : n ≠ p*i := fun z => d ⟨i,z⟩
      simp [f,mark,ne]
    rw [v,S_zeros,m]
    simp [d]
  rw [e,split,flip N (N/p) f]
  unfold size
  apply congrArg (_ + ·)
  apply S_congr
  intro j hj bj
  have u := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mp bj
  rw [Nat.mul_comm] at u
  unfold f
  rw [scale,sumMark,ite_eq_left ⟨Nat.mul_pos (by omega) hj,u⟩,Nat.mul_one]

theorem exchange {T : List Nat} {p q : Nat} (t : Primes T) (hp : Prime p) (hq : Prime q)
    (a : p ∉ T) (b : q ∉ T) (le : p ≤ q) (N : Nat) :
    size N (q::T) ≤ size N (p::T) := by
  rw [marginal t hp a,marginal t hq b]
  have lt := Nat.div_le_div_left (a:=N) le (by have := hp.1; omega)
  have monoS : ∀ i j, i ≤ j → ∀ g, S i g ≤ S j g := by
    intro i j
    induction j with
    | zero => intro h g; rw [show i = 0 by omega]; exact Nat.le_refl _
    | succ j ih =>
      intro h g
      by_cases eq : i = j+1
      · rw [eq]; exact Nat.le_refl _
      have := ih (by omega) g
      rw [S]
      omega
  exact Nat.add_le_add_left (monoS _ _ lt _) _

def Ordered (rows : List (Nat × Nat)) :=
  (∀ a ∈ rows, Prime a.1 ∧ Prime a.2 ∧ a.1 ≤ a.2) ∧
  rows.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2)

/-- Match two increasing prime lists position by position, with
    the smaller prime in each left column. -/
theorem dominate (N : Nat) (rows : List (Nat × Nat)) (ord : Ordered rows)
    (pre : List Nat) (pr : Primes pre)
    (lt : ∀ p ∈ pre, ∀ a ∈ rows, p < a.1) :
    size N (pre ++ rows.map Prod.snd) ≤ size N (pre ++ rows.map Prod.fst) := by
  induction rows generalizing pre with
  | nil => simp
  | cons a t ih =>
    obtain ⟨pa,qa,le⟩ := ord.1 a (by simp)
    obtain ⟨next,rest⟩ := List.pairwise_cons.mp ord.2
    have tail : Ordered t := ⟨fun b h => ord.1 b (by simp [h]),rest⟩
    let T := pre ++ t.map Prod.snd
    have pri : Primes T := by
      intro p hp
      rcases List.mem_append.mp hp with g|g
      · exact pr _ g
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp g
      exact (tail.1 _ hb).2.1
    have ext : ∀ p ∈ T, p < a.1 ∨ a.2 < p := by
      intro p hp
      rcases List.mem_append.mp hp with g|g
      · exact Or.inl (lt p g a (by simp))
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp g
      exact Or.inr (next _ hb).2
    have step := exchange pri pa qa
      (fun h => by have := ext a.1 h; omega) (fun h => by have := ext a.2 h; omega) le N
    have last := ih tail (a.1::pre)
      (by intro i h; rcases List.mem_cons.mp h with rfl|e; exact pa; exact pr i e)
      (by intro i h b hb; rcases List.mem_cons.mp h with rfl|e
          · exact (next b hb).1
          · exact lt i e b (by simp [hb]))
    have move (i : Nat) (L : List Nat) :
        size N (pre ++ (i::L)) = size N (i::(pre ++ L)) :=
      cover_congr (fun z => by simp; grind) N
    rw [List.map_cons,List.map_cons,move,move]
    exact Nat.le_trans step last

theorem assigned_le_covered {f : Nat → Nat} {N : Nat}
    (ok : ∀ n, 1 < n → n ≤ N → ¬ Prime n → 1 < f n ∧ f n < n ∧ f n ∣ n)
    (T : List Nat) : assignedCount N f T ≤ size N T := by
  apply mono
  intro n _ bn
  unfold flag
  split
  next h =>
    have u := ok n h.1 bn h.2.1
    rw [ite_eq_left (show Covers T n from ⟨f n,h.2.2,u.2⟩)]; exact Nat.le_refl _
  next => omega

theorem majorization {N : Nat} {f : Nat → Nat} {rows : List (Nat × Nat)}
    (ok : ∀ n, 1 < n → n ≤ N → ¬ Prime n → 1 < f n ∧ f n < n ∧ f n ∣ n)
    (ord : Ordered rows)
    (initial : ∀ p ∈ rows.map Prod.fst, ∀ q, Prime q → q ≤ p → q ∈ rows.map Prod.fst) :
    assignedCount N f (rows.map Prod.snd) ≤ assignedCount N root (rows.map Prod.fst) := by
  have t := dominate N rows ord [] (by simp [Primes]) (by simp)
  simp only [List.nil_append] at t
  apply Nat.le_trans (assigned_le_covered ok _) (Nat.le_trans t _)
  apply mono
  intro n _ _
  unfold flag
  split
  next h =>
    obtain ⟨p,hp,l,d⟩ := h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp hp
    have pp : Prime p := eq ▸ (ord.1 a ha).1
    have hn := Nat.lt_trans pp.1 l
    have neg : ¬ Prime n := by
      intro u
      have := prime_dvd pp u d
      omega
    have mem := initial p hp _ (spec hn).1 (min_div hn pp.1 d)
    rw [ite_eq_left ⟨hn,neg,mem⟩]; exact Nat.le_refl _
  next => omega


/-- Partial summation without subtraction of prefix counts.
    Every decreasing nonnegative integer weight preserves prefix dominance. -/
theorem weighted_prefix {f g w : Nat → Nat} {N : Nat}
    (dom : ∀ i, i ≤ N → S i f ≤ S i g)
    (down : ∀ i j, 0 < i → i ≤ j → j ≤ N → w j ≤ w i) :
    S N (fun i => w i * f i) ≤ S N (fun i => w i * g i) := by
  have step : ∀ n, n ≤ N → ∀ t, t ≤ w n →
      S n (fun i => (w i - t)*f i) ≤ S n (fun i => (w i - t)*g i) := by
    intro n
    induction n with
    | zero => intro _ _ _; simp [S]
    | succ n ih =>
      intro b t ht
      have splitoff (a : Nat → Nat) :
          S (n+1) (fun i => (w i - t)*a i) =
          S n (fun i => (w i - w (n+1))*a i) + (w (n+1)-t)*S (n+1) a := by
        have h : S (n+1) (fun i => (w i - t)*a i) =
            S (n+1) (fun i => (w i - w (n+1))*a i + (w (n+1)-t)*a i) := by
          apply S_congr
          intro i hi bi
          have := down i (n+1) hi bi b
          rw [← Nat.add_mul,show w i - w (n+1) + (w (n+1)-t) = w i - t by omega]
        rw [h,split,scale,S,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      rw [splitoff f,splitoff g]
      apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (dom _ b))
      by_cases z : n = 0
      · rw [z]; simp [S]
      exact ih (by omega) _ (down _ _ (by omega) (by omega) b)
  simpa using step N (Nat.le_refl _) 0 (Nat.zero_le _)

noncomputable def load (N : Nat) (w f : Nat → Nat) (ps : List Nat) :=
  S N (fun n => w n * flag (1 < n ∧ ¬ Prime n ∧ f n ∈ ps))

theorem weighted_majorization {N : Nat} {f w : Nat → Nat} {rows : List (Nat × Nat)}
    (ok : ∀ n, 1 < n → n ≤ N → ¬ Prime n → 1 < f n ∧ f n < n ∧ f n ∣ n)
    (ord : Ordered rows)
    (initial : ∀ p ∈ rows.map Prod.fst, ∀ q, Prime q → q ≤ p → q ∈ rows.map Prod.fst)
    (down : ∀ i j, 0 < i → i ≤ j → j ≤ N → w j ≤ w i) :
    load N w f (rows.map Prod.snd) ≤ load N w root (rows.map Prod.fst) := by
  apply weighted_prefix _ down
  intro i bi
  exact majorization (N:=i) (fun n h b c => ok n h (by omega) c) ord initial

/-- K can be a common multiple of 1,...,N. This gives exact reciprocal
    powers after a common scaling. K = N gives the rounded version. -/
theorem power_order {N : Nat} {f : Nat → Nat} {rows : List (Nat × Nat)}
    (ok : ∀ n, 1 < n → n ≤ N → ¬ Prime n → 1 < f n ∧ f n < n ∧ f n ∣ n)
    (ord : Ordered rows)
    (initial : ∀ p ∈ rows.map Prod.fst, ∀ q, Prime q → q ≤ p → q ∈ rows.map Prod.fst)
    (K k : Nat) :
    load N (fun n => (K/n)^k) f (rows.map Prod.snd) ≤
    load N (fun n => (K/n)^k) root (rows.map Prod.fst) :=
  weighted_majorization ok ord initial (fun _ _ hi le _ =>
    Nat.pow_le_pow_left (Nat.div_le_div_left le hi) k)

end Sieve.Prune
