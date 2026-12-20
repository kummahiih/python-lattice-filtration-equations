import LatticeFiltration.Sieve.Prune

/-! A coordinate e_n survives in the filter at i just when i divides n
    and no other non-unit divisor has equal or higher priority.
    The two choices of priority below do not require a list of primes. -/
namespace Sieve.Prune
open DivisibilityWalk.Finite
open Classical

def Wins (score : Nat → Nat) (i n : Nat) : Prop :=
  1 < i ∧ i ∣ n ∧ ∀ j, 1 < j → j ∣ n → j ≠ i → score j < score i

def F (i : Nat) (z : Nat → Int) (n : Nat) : Int := if i ∣ n then z n else 0
noncomputable def piece (score : Nat → Nat) (i : Nat) (z : Nat → Int) (n : Nat) : Int :=
  if Wins score i n then z n else 0

/-- Intersection with every higher-priority kernel, on a single axis.
    This version also excludes ties. The maxima below are strict. -/
theorem kernels {s : Nat → Nat} {i n : Nat} (hi : 1 < i) (z : Nat → Int) :
    piece s i z n =
    if ∀ j, 1 < j → j ≠ i → s i ≤ s j → ¬ j ∣ n then F i z n else 0 := by
  have t : Wins s i n ↔ (∀ j, 1 < j → j ≠ i → s i ≤ s j → ¬ j ∣ n) ∧ i ∣ n := by
    constructor
    · exact fun h => ⟨fun j hj e l d => Nat.not_lt_of_ge l (h.2.2 _ hj d e),h.2.1⟩
    exact fun h => ⟨hi,h.2,fun j hj d e => Nat.lt_of_not_ge (fun l => h.1 j hj e l d)⟩
  unfold piece F
  rw [t]
  split <;> split <;> grind

theorem unique {s : Nat → Nat} {i j n : Nat} (hi : Wins s i n) (hj : Wins s j n) :
    i = j := by
  by_cases e : i = j
  · exact e
  have := hi.2.2 _ hj.1 hj.2.1 (Ne.symm e)
  have := hj.2.2 _ hi.1 hi.2.1 e
  omega

theorem idempotent (s : Nat → Nat) (i : Nat) (z : Nat → Int) :
    piece s i (piece s i z) = piece s i z := by
  funext n
  unfold piece
  split <;> simp_all

theorem disjoint {i j : Nat} (ne : i ≠ j) (s : Nat → Nat) (z : Nat → Int) :
    piece s i (piece s j z) = fun _ => 0 := by
  funext n
  by_cases h : Wins s i n
  · have g : ¬ Wins s j n := fun u => ne (unique h u)
    simp [piece,g]
  simp [piece,h]

theorem wins_root {s : Nat → Nat} {n i : Nat} (hn : 1 < n)
    (earlier : ∀ j, 1 < j → j ∣ n → j ≠ root n → s j < s (root n)) :
    Wins s i n ↔ root n = i := by
  have t : Wins s (root n) n := ⟨(spec hn).1.1,(spec hn).2.1,earlier⟩
  exact ⟨unique t,by rintro rfl; exact t⟩

/-- The order on principal filters by rank alone is enough. -/
theorem by_rank {N i n : Nat} (hn : 1 < n) (bn : n ≤ N) :
    Wins (fun j => N/j) i n ↔ root n = i := by
  apply wins_root hn
  intro j hj d ne
  by_cases h : Prime n
  · rw [fixed h] at ne
    rcases h.2 j d with g|g <;> omega
  have t := min_div hn hj d
  have pp := (spec hn).1.1
  exact floor_injective (Nat.le_trans (square_le hn h) bn) (by omega) (by omega)

theorem upper {x N : Nat} (hN : 56 ≤ N) (hx : 1 < x) (bx : x ≤ N)
    (hc : ¬ Prime x) : 8 ≤ deg N (root x) ∧ deg N x < deg N (root x) := by
  obtain ⟨p,hp,l,d,g,u⟩ := uphill hN hx bx hc
  have a := (spec hx).2.2 _ hp d
  have pp := (spec hx).1
  have v := Nat.div_le_div_left (a:=N) a (by have := pp.1; omega)
  rw [prime_degree hp (by omega)] at g u
  rw [prime_degree pp (by omega)]
  omega

theorem lower_multiple {p n N : Nat} (hp : Prime p) (d : p ∣ n) (hn : 1 < n)
    (bn : n ≤ N) (ne : p ≠ n) : deg N n < max 8 (deg N p) := by
  obtain ⟨j,rfl⟩ := d
  have hj : 1 < j := by
    by_cases h : j = 0 ∨ j = 1
    · rcases h with z|z <;> simp [z] at hn ne
    omega
  exact drop hp hj bn

theorem strongest {x z N : Nat} (hN : 56 ≤ N) (hx : 1 < x) (bx : x ≤ N)
    (hc : ¬ Prime x) (hz : 1 < z) (bz : z ≤ N) (az : adj x z = 1)
    (ne : z ≠ root x) : deg N z < deg N (root x) := by
  have u := upper hN hx bx hc
  obtain ⟨hp,d,_⟩ := spec hx
  have pp := hp.1
  have sm := Nat.le_trans (square_le hx hc) bx
  have bp := Nat.le_trans (Nat.le_of_dvd (show 0 < x by omega) d) bx
  unfold adj at az
  split at az
  next edge =>
    rcases edge.2 with m|m
    · have h := lower_multiple hp (Nat.dvd_trans d m) hz bz (Ne.symm ne)
      omega
    by_cases hq : Prime z
    · have t := min_div hx hz m
      have g := floor_injective (N:=N) (q:=z) sm (by omega) (by omega)
      rwa [prime_degree hq bz,prime_degree hp bp]
    have b := upper hN hz bz hq
    have q := spec hz
    have a := min_div hx q.1.1 (Nat.dvd_trans q.2.1 m)
    have l := Nat.le_of_dvd (by omega : 0 < z) q.2.1
    have v := Nat.div_le_div_left (a:=N) a (by omega)
    rw [prime_degree q.1 (by omega)] at b
    rw [prime_degree hp bp]
    omega
  contradiction

/-- The reverse order of the common-tail canonical flag gives exactly
    the same decomposition. Use the original degrees throughout. -/
theorem by_flag {N i n : Nat} (hN : 56 ≤ N) (hn : 1 < n) (bn : n ≤ N) :
    Wins (D N) i n ↔ root n = i := by
  apply wins_root hn
  intro j hj d ne
  by_cases h : Prime n
  · rw [fixed h] at ne
    rcases h.2 j d with g|g <;> omega
  have u := upper hN hn bn h
  have a := (strike_info (unique_strike hn h).1).2.2.2.2
  have b := (spec hn).1.1
  have c := Nat.le_of_dvd (show 0 < n by omega) d
  rw [rowD (by omega) (by omega),rowD (by omega) (by omega)]
  by_cases eq : j = n
  · rw [eq]; exact u.2
  exact strongest hN hn bn h hj (by omega)
    (by rw [adj,ite_eq_left ⟨Ne.symm eq,Or.inr d⟩]) ne

/-- The surviving strict rows, defined without a primality oracle. -/
def Live (N : Nat) (s : Nat → Nat) (i : Nat) :=
  ∃ n, 1 < n ∧ n ≤ N ∧ i ≠ n ∧ Wins s i n

theorem live_iff {N i : Nat} {s : Nat → Nat}
    (good : ∀ n j, 1 < n → n ≤ N → (Wins s j n ↔ root n = j)) :
    Live N s i ↔ Prime i ∧ i*i ≤ N := by
  constructor
  · rintro ⟨n,hn,bn,ne,t⟩
    have a := strike_info (show Strike i n from ⟨hn,(good _ _ hn bn).mp t,ne⟩)
    exact ⟨a.1,Nat.le_trans a.2.2.2.1 bn⟩
  rintro ⟨p,b⟩
  have lt := mul_lt p.1 p.1
  have t := Nat.lt_trans p.1 lt
  exact ⟨i*i,t,b,Nat.ne_of_lt lt,(good _ _ t b).mpr (square p)⟩

end Sieve.Prune
