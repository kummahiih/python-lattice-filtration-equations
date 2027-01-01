import Persistence.Boundary
import Persistence.Semistable

/-! Exact determinant and cutoff interpretation of a persistence boundary. -/
noncomputable section
namespace Persistence
open Module Submodule
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
variable {U V W : Submodule ℝ E} {a b : ℝ} {m k : ℕ}

def sqVol (M : Submodule ℤ E) (U V : Submodule ℝ E) :=
  vol (quotient M U V) (block U V) ^ 2
def width (U V : Submodule ℝ E) := finrank ℝ (block U V)

theorem width_cast (h : U ≤ V) : (width U V : ℝ) = dim V - dim U := by
  apply eq_sub_of_add_eq
  unfold width dim
  exact_mod_cast block_rank h

theorem Face.positive (f : Face M U V a) : 0 < sqVol M U V := by
  have := quotient_discrete f.left.1 V
  exact pow_pos (block_full f.lt.le le_rfl f.right.1).vol_pos _

theorem Face.log_squared (f : Face M U V a) :
    Real.logb 2 (sqVol M U V) = 2 * a * width U V := by
  have c := quotient_cost f.left.1 f.right.1 f.lt.le le_rfl
  rw [f.tie] at c
  rw [sqVol,Real.logb_pow,← cost,c,width_cast f.lt.le]
  push_cast
  ring

def ratio (M : Submodule ℤ E) (U V W : Submodule ℝ E) :=
  (sqVol M V W) ^ (width U V) / (sqVol M U V) ^ (width V W)
def power (U V W : Submodule ℝ E) := 2 * width U V * width V W

theorem log_ratio (l : Face M U V a) (r : Face M V W b) :
    Real.logb 2 (ratio M U V W) = power U V W * (b-a) := by
  rw [ratio,Real.logb_div (pow_pos r.positive _).ne' (pow_pos l.positive _).ne',
    Real.logb_pow,Real.logb_pow,l.log_squared,r.log_squared,power]
  push_cast
  ring

theorem power_pos (l : U < V) (r : V < W) : (0 : ℝ) < power U V W := by
  rw [power,Nat.cast_mul,Nat.cast_mul,width_cast l.le,width_cast r.le]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr (dim_strict l))) (sub_pos.mpr (dim_strict r))

theorem stage_persistence (l : Face M U V a) (r : Face M V W b) (hm : 0 < m) :
    (∀ N, Between M N m → Vertex N V) ↔ (m : ℝ) ^ power U V W < ratio M U V W := by
  have p := div_pos (pow_pos r.positive (width U V)) (pow_pos l.positive (width V W))
  rw [(universal l r hm).2,lt_iff_not_ge,lt_iff_not_ge,
    ← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (show 0 < ratio M U V W from p)
    (pow_pos (Nat.cast_pos.mpr hm) _),
    log_ratio l r,Real.logb_pow,mul_le_mul_iff_right₀ (power_pos l.lt r.lt)]

theorem stage_tie (l : Face M U V a) (r : Face M V W b) (hm : 0 < m)
    (eq : (m : ℝ) ^ power U V W = ratio M U V W) :
    ∃ N, Worst M N V m ∧ ¬ Vertex N V := by
  obtain ⟨N,d⟩ := worst_exists (M := M) V hm
  refine ⟨N,d,?_⟩
  have e := congrArg (Real.logb 2) eq
  rw [Real.logb_pow,log_ratio l r] at e
  have tie := mul_left_cancel₀ (power_pos l.lt r.lt).ne' e
  rintro ⟨s,t,st,p,q⟩
  linarith [((d.closed l r s).mp p).1,((d.closed l r t).mp q).2]

theorem verify_boundary (l : Face M U V a) (r : Face M V W b)
    (lo : (k : ℝ) ^ power U V W < ratio M U V W)
    (hi : ratio M U V W ≤ ((k+1 : ℕ) : ℝ) ^ power U V W) (hm : 0 < m) :
    (∀ N, Between M N m → Vertex N V) ↔ m ≤ k := by
  rw [stage_persistence l r hm]
  constructor
  · intro test
    by_contra! h
    exact test.not_ge (hi.trans (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (Nat.succ_le_of_lt h)) _))
  · intro h
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) _) lo



def Adjacent (M : Submodule ℤ E) (U V : Submodule ℝ E) : Prop :=
  Vertex M U ∧ Vertex M V ∧ U < V ∧ ∀ T, U < T → T < V → ¬ Vertex M T

theorem Adjacent.face (h : Adjacent M U V) : Face M U V (slope M U V) := by
  obtain ⟨u,v,uv,none⟩ := id h
  obtain ⟨s,_,_,l,_⟩ := id u
  obtain ⟨t,_,_,r,_⟩ := id v
  have sem := (block_semistable_iff l.1 r.1 uv).mpr (fun T ut tv x =>
    none T ut tv ((splice h.1 h.2.1 ut.le tv.le).mpr x))
  have base := (block_support l.1 uv.le).mp sem
  have a : Inside M ⊥ U U s := ⟨l.1,bot_le,le_rfl,fun T ht _ _ => l.2 _ ht⟩
  have b : Inside M V ⊤ V t := ⟨r.1,le_rfl,le_top,fun T ht _ _ => r.2 _ ht⟩
  have left := a.raise ((slope_right uv s).mpr (l.2 V r.1))
  have right := b.lower ((slope_left uv t).mpr (r.2 U l.1))
  have c := left.paste (base.glue right)
  exact ⟨uv,⟨l.1,fun X hx => c.best X hx bot_le le_top⟩,
    ⟨r.1,fun X hx => (chord_tie M uv).ge.trans (c.best X hx bot_le le_top)⟩⟩

theorem canonical_test (l : Adjacent M U V) (r : Adjacent M V W) (hm : 0 < m) :
    (∀ N, Between M N m → Vertex N V) ↔ (m : ℝ) ^ power U V W < ratio M U V W :=
  stage_persistence l.face r.face hm

end Persistence
