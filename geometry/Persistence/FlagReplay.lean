import Persistence.FlagTables
import Persistence.PriceInput

/-! Executable reference sums. The two coordinate tests use one table for
each grade and the same table at every prefix. -/
namespace Persistence.Replay
open LatticeFiltration AdaptiveFlags FlagRepresentatives FiniteIncidence Profile
open PrimeFlags (rankList Schedule flags pairs multinomial)
variable {d n p : ℕ} [Fact p.Prime] {r : Fin d → ℕ}

def scheduleDec : ∀ (ns w : List ℕ), Decidable (Schedule ns w)
  | [], w => by rw [Schedule]; infer_instance
  | k :: ns, w => by
    letI := scheduleDec ns (PrimeFlags.rest w)
    rw [Schedule,PrimeFlags.Shuffle]
    infer_instance

def words (ns : List ℕ) : Finset (List ℕ) :=
  letI := scheduleDec ns
  (Finset.univ.image (fun f : Fin ns.sum → Fin ns.length =>
    List.ofFn (fun i => (f i).val))).filter (Schedule ns)

theorem words_eq (ns : List ℕ) : words ns = Packing.schedules ns := by
  ext
  simp only [words,Packing.schedules,Finset.mem_filter]

def dualHit (T : Fin (n+1) → V p n → Bool) (a : Fin (n+1)) :=
  ∃ i : Fin n, ∀ x, T a x = true → dot x (axis i) = 0

def primalHit (T : Fin (n+1) → V p n → Bool) (a : Fin (n+1)) :=
  ∃ i : Fin n, T a (axis i) = true

def pass (A : Fin d → ℚ) (T : Table p r) (w : List ℕ) : Prop :=
  ∀ i j (a : Fin (r i+1)) (b : Fin (r j+1)),
    Ordering.prefixTest (exposed r A p) w.reverse i j a b →
    (certified r A p i → ¬ (dualHit (T i) a ∧ primalHit (T j) b)) ∧
    (¬ certified r A p i → a.val = 0 ∨ b.val = r j)

instance (A : Fin d → ℚ) (T : Table p r) (w : List ℕ) : Decidable (pass A T w) := by
  unfold pass Ordering.prefixTest dualHit primalHit
  infer_instance

private theorem hit (S : V p n → Prop) :
    Hit (coordinates (Fin p) n) S ↔ ∃ i, S (axis i) := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,h _ rfl⟩
  rintro ⟨i,h⟩
  exact coordinate_hit _ i h

theorem Reads.pass_iff {T : Table p r} {F : Flags (Fin p) r}
    (a : Reads T F) (A : Fin d → ℚ) (w : List ℕ) :
    pass A T w ↔ mixed (exposed r A p) (certified r A p) w.reverse F := by
  simp only [pass,dualHit,primalHit,a _ _ _,mixed,hit,AdaptiveFlags.annihilator]
  exact ⟨fun h i j x y test hx hy => h i j ⟨x,Nat.lt_succ_of_le hx⟩ ⟨y,Nat.lt_succ_of_le hy⟩ test,
    fun h i j x y test => h i j x y test (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt)⟩

/-- For every flag table in the reference replay, choose thresholds
once. Their prerequisite rows work across all prices and all words. -/
theorem pass_thresholds {T : Table p r} (mem : T ∈ tables p r)
    (pos : ∀ i, 0 < r i) :
    ∃ B C : Fin d → ℕ, (∀ i, 1 ≤ B i ∧ B i ≤ r i ∧ C i < r i) ∧
      ∀ (A : Fin d → ℚ) (w : List ℕ), pass A T w ↔
        ∀ i j x y, Ordering.prefixTest (exposed r A p) w.reverse i j x y →
          x ≤ r i → y ≤ r j →
          JointEndpoints.required (decide (certified r A p i)) (B i) (C j) (r j) x ≤ y := by
  obtain ⟨X,rfl⟩ := (mem_tables T).mp mem
  obtain ⟨B,C,ok,test⟩ := JointEndpoints.prerequisites
    (Ordering.zero_ne_one (prime p)) pos (forget X)
  refine ⟨B,C,ok,fun A w => ?_⟩
  rw [(reads X).pass_iff]
  have criterion (i j) (x y) (hy : y ≤ r j) :=
    test i j x y (decide (certified r A p i)) hy
  simp only [ne_eq,decide_eq_true_eq] at criterion
  exact ⟨fun h i j x y atCut hx hy => (criterion i j x y hy).mp (h i j x y atCut hx hy),
    fun h i j x y atCut hx hy => (criterion i j x y hy).mpr (h i j x y atCut hx hy)⟩

def good (p : ℕ) [Fact p.Prime] (r : Fin d → ℕ) (A : Fin d → ℚ) : ℕ :=
  ∑ T ∈ tables p r, ∑ w ∈ words (rankList r) with pass A T w, p ^ pairs w

def lower (p : ℕ) [Fact p.Prime] (r : Fin d → ℕ) (A : Fin d → ℚ) : ℚ :=
  (good p r A : ℚ) / flags p (rankList r).sum

def upper (p : ℕ) (r : Fin d → ℕ) (A : Fin d → ℚ) : ℚ :=
  ((∑ w ∈ words (rankList r) with upperTest r A p w, p ^ pairs w : ℕ) : ℚ) /
    multinomial p (rankList r)

/-- Count every internal tuple once. Existence of a matrix, equality
of the table and bijectivity of the chain observation are all proved. -/
theorem good_count (A : Fin d → ℚ) :
    PrimeFlags.Count (mixedEvent p r (exposed r A p) (certified r A p)) (good p r A) := by
  classical
  let Q := fun (w : List ℕ) (L : PrimeFlags.ChainTuple p r) =>
    mixed (exposed r A p) (certified r A p) w.reverse (history (prime p) L)
  suffices Packing.wordTotal (prime p) Q = good p r A by
    rw [← this]
    exact Packing.count_words (prime p) Q
  choose X hx using fun L : PrimeFlags.ChainTuple p r => forget_onto (history (prime p) L)
  have read (L) : Reads (table (X L)) (history (prime p) L) := hx L ▸ reads (X L)
  rw [good,words_eq,Packing.wordTotal]
  apply Finset.sum_bij (fun L _ => table (X L))
  · exact fun L _ => (mem_tables _).mpr ⟨_,rfl⟩
  · intro L _ K _ eq
    exact (chain_history (prime p)).1 ((read L).flag (eq.symm ▸ read K))
  · intro T ht
    obtain ⟨B,rfl⟩ := (mem_tables _).mp ht
    obtain ⟨L,hL⟩ := (chain_history (prime p)).2 (forget B)
    exact ⟨L,Packing.mem_tuples _ _,(read L).unique (hL.symm ▸ reads B)⟩
  · intro L _
    have eq (w : List ℕ) : pass A (table (X L)) w ↔ Q w L := (read L).pass_iff A w
    exact Finset.sum_congr (by ext w; simp only [Finset.mem_filter,eq]) (fun _ _ => rfl)

theorem upper_eq (A : Fin d → ℚ) (p : ℕ) :
    upper p r A = Packing.scheduleProbability p (rankList r) (upperTest r A p) := by
  simp only [upper,words_eq,Packing.scheduleProbability,Packing.scheduleMass,Packing.pairs_reverse]
  congr 3
  ext; simp only [Finset.mem_filter]

end Persistence.Replay
