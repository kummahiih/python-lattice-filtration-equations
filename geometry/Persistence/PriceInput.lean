import Persistence.Certificate
import Persistence.Mean
import Persistence.DropSafe

/-! CCXXX §10. The price tests take only positive integral widths,
rational squared covolumes and the prime. A separate condition binds
the rational data to the actual Euclidean grades. -/
namespace Persistence.Profile
open Module Submodule FiniteIncidence Adaptation

variable {d : ℕ}

def cutRatio (r : Fin d → ℕ) (A : Fin d → ℚ) (i j : Fin d) : ℚ :=
  (A j) ^ r i / (A i) ^ r j

def cutPower (r : Fin d → ℕ) (i j : Fin d) : ℕ :=
  2 * r i * r j

/-- Equality is vulnerable. The last grade has no outgoing cut. -/
def exposed (r : Fin d → ℕ) (A : Fin d → ℚ) (p : ℕ) (i : Fin d) : Prop :=
  ∃ j : Fin d, j.val = i.val + 1 ∧ cutRatio r A i j ≤ (p : ℚ) ^ cutPower r i j

def smallPrice (p e m : ℕ) (Q : ℚ) : Prop :=
  m = 1 ∨ ((p : ℚ) ^ e / Q) ^ (2 * (5*m - 4)) < (4/3 : ℚ) ^ (3*e)

/-- The comparison is invoked only on vulnerable cuts. At a cutoff
tie between higher ranks the strict test fails. -/
def certified (r : Fin d → ℕ) (A : Fin d → ℚ) (p : ℕ) (i : Fin d) : Prop :=
  exposed r A p i ∧ ∃ j : Fin d, j.val = i.val + 1 ∧
    smallPrice p (cutPower r i j) (max (r i) (r j)) (cutRatio r A i j)

/-- Avoid negative exponents. When the left fraction of drops is
no greater, the strict initial gap already orders the two means. -/
def meanOrder (p r s a b : ℕ) (Q : ℚ) : Prop :=
  a*s ≤ b*r ∨ (p : ℚ) ^ (2 * (a*s - b*r)) < Q

def upperTest (r : Fin d → ℕ) (A : Fin d → ℚ) (p : ℕ) (w : List ℕ) : Prop :=
  ∀ t ≤ w.length, ∀ i j : Fin d, j.val = i.val + 1 →
    meanOrder p (r i) (r j) ((w.reverse.take t).count i.val)
      ((w.reverse.take t).count j.val) (cutRatio r A i j)

variable {r : Fin d → ℕ} {A : Fin d → ℚ} {p : ℕ} {i : Fin d}

instance : Decidable (exposed r A p i) := by unfold exposed; infer_instance

instance : Decidable (certified r A p i) := by unfold certified smallPrice; infer_instance

instance {w : List ℕ} : Decidable (upperTest r A p w) := by
  unfold upperTest meanOrder
  infer_instance

theorem certified_exposed (c : certified r A p i) : exposed r A p i := c.1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] (z : Profile M d)

def BoundInput (A : Fin d → ℚ) : Prop :=
  ∀ i, (A i : ℝ) = sqVol M (z.F i.castSucc) (z.F i.succ)

theorem grade_face (h : z.Exact) (i : Fin d) :
    Face M (z.F i.castSucc) (z.F i.succ) (z.mean i) := by
  apply Adjacent.face
  refine ⟨z.vertex h _,z.vertex h _,z.step i,?_⟩
  intro U lo hi v
  obtain ⟨j,rfl⟩ := (h U).mp v
  have a : i.val < j.val := z.mono.lt_iff_lt.mp lo
  have b : j.val < i.val + 1 := z.mono.lt_iff_lt.mp hi
  omega

theorem input_pos (h : z.Exact) (data : z.BoundInput A) (i : Fin d) :
    0 < A i := by
  have pos := (z.grade_face h i).positive
  rw [← data i] at pos
  exact_mod_cast pos

theorem ratio_log (h : z.Exact) (data : z.BoundInput A) (i j : Fin d)
    (adj : j.val = i.val + 1) :
    0 < (cutRatio z.width A i j : ℝ) ∧
    Real.logb 2 (cutRatio z.width A i j : ℝ) = cutPower z.width i j * z.gap i := by
  have pi : 0 < (A i : ℝ) := by exact_mod_cast z.input_pos h data i
  have pj : 0 < (A j : ℝ) := by exact_mod_cast z.input_pos h data j
  rw [cutRatio,Rat.cast_div,Rat.cast_pow,Rat.cast_pow]
  refine ⟨by positivity,?_⟩
  rw [Real.logb_div (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    data i,data j,(z.grade_face h i).log_squared,(z.grade_face h j).log_squared,
    z.gap_at i j adj,cutPower]
  unfold Persistence.width width
  push_cast
  ring

end Persistence.Profile
