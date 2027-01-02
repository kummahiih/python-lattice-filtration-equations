import Persistence.MixedTests

/-! A finite, executable reference for the internal flags in CCXXX §10.
Enumerate matrices and contragredients over Fin p. Remove repeated flags
by comparing their kernel tables, including all prefixes on the same
matrix. This deliberately does not optimize the enumeration. -/
namespace Persistence.Replay
open LatticeFiltration AdaptiveFlags FlagRepresentatives FiniteIncidence
variable {d n p : ℕ} [Fact p.Prime] {r : Fin d → ℕ}

abbrev V (p n : ℕ) := Vec (Fin p) n
abbrev Rows (p n : ℕ) := Fin n → V p n

def act (B : Rows p n) (x : V p n) : V p n := fun i => dot x (B i)

def valid (B : Rows p n × Rows p n) :=
  Onto (act B.1) ∧ Onto (act B.2) ∧
  ∀ x y, dot (act B.1 x) (act B.2 y) = dot x y

instance (B : Rows p n × Rows p n) : Decidable (valid B) := by
  unfold valid Onto
  infer_instance

def toMatrix (B : {B : Rows p n × Rows p n // valid B}) : AdaptiveFlags.GL (Fin p) n :=
  ⟨_,_,B.property.1,B.property.2.1,B.property.2.2⟩

private theorem represents (X : AdaptiveFlags.GL (Fin p) n) : ∃ B, act B = X.act := by
  choose B h using fun i : Fin n => X.dualOnto (axis i)
  refine ⟨B,?_⟩
  funext x i
  rw [act,← X.isPair,h,dot_axis]

theorem matrices_onto (X : AdaptiveFlags.GL (Fin p) n) : ∃ B, toMatrix B = X := by
  obtain ⟨B,b⟩ := represents X
  obtain ⟨D,d⟩ := represents X.flip
  change act D = X.dual at d
  have ok : valid (B,D) := by
    change Onto (act B) ∧ Onto (act D) ∧ ∀ x y, dot (act B x) (act D y) = dot x y
    rw [b,d]
    exact ⟨X.onto,X.dualOnto,X.isPair⟩
  exact ⟨⟨(B,D),ok⟩,AdaptiveFlags.GL.ext _ _ (congrFun b)⟩

abbrev Table (p : ℕ) (r : Fin d → ℕ) :=
  ∀ i, Fin (r i + 1) → V p (r i) → Bool

def table (X : Matrices (Fin p) r) : Table p r :=
  fun i h x => decide (∀ j : Fin (r i), j.val < h.val → (X i).act x j = 0)

def tables (p : ℕ) [Fact p.Prime] (r : Fin d → ℕ) : Finset (Table p r) :=
  Finset.univ.image (fun (B : ∀ i, {B : Rows p (r i) × Rows p (r i) // valid B}) =>
    table (fun i => toMatrix (B i)))

theorem mem_tables (T : Table p r) :
    T ∈ tables p r ↔ ∃ X : Matrices (Fin p) r, table X = T := by
  simp only [tables,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨X,rfl⟩
  choose B e using fun i => matrices_onto (X i)
  exact ⟨B,congrArg table (funext e)⟩

def Reads (T : Table p r) (F : Flags (Fin p) r) : Prop :=
  ∀ i (h : Fin (r i + 1)) x, T i h x = true ↔ (F i).val h x

theorem reads (X : Matrices (Fin p) r) : Reads (table X) (forget X) :=
  fun _ _ _ => decide_eq_true_iff

theorem Reads.unique {T U : Table p r} {F : Flags (Fin p) r}
    (a : Reads T F) (b : Reads U F) : T = U := by
  funext i h x
  exact Bool.eq_iff_iff.mpr ((a i h x).trans (b i h x).symm)

theorem Reads.flag {T : Table p r} {F G : Flags (Fin p) r}
    (a : Reads T F) (b : Reads T G) : F = G := by
  funext i
  apply Subtype.ext
  funext h x
  have e := (a i ⟨min h (r i),by omega⟩ x).symm.trans (b i _ x)
  have cut (H : Flag (Fin p) (r i)) : H.val (min h (r i)) x ↔ H.val h x := by
    obtain ⟨X,rfl⟩ := toFlag_onto H
    change (∀ j : Fin (r i), j.val < min h (r i) → X.act x j = 0) ↔
      (∀ j : Fin (r i), j.val < h → X.act x j = 0)
    simp [lt_min_iff]
  exact propext ((cut _).symm.trans (e.trans (cut _)))

end Persistence.Replay
