import LatticeFiltration.NeuralPruning

/-! CCXXVIII. Sharp constants for families of spectral data.
The existence of Euclidean layers with the specified eigenspaces and
flags is the geometric part of the proof in the chapter. The statements
here do not assume any lower bound on an approximation ratio. -/
namespace LatticeFiltration.NeuralSharpness
open Lean.Grind Std LatticeFiltration.NeuralPruning

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Channel labels may always be enumerated by natural numbers. -/
structure Trial (R : Type) [Field R] [LE R] [LT R] where
  X : List Nat
  Y : List Nat
  sub : Y.Sublist X
  a : R
  b : R
  M : Layer X a b

namespace Trial

def chosen (t : Trial R) := t.X.take t.Y.length

def SortedBy (t : Trial R) (f : Nat → R) : Prop :=
  t.X.Pairwise (fun i j => f i ≤ f j)

def Uniform (family : Trial R → Prop) (K C : R) : Prop :=
  ∀ t, family t → t.b ≤ t.a*K → t.SortedBy t.M.scale →
    t.M.loss t.chosen ≤ C * t.M.loss t.Y

/-- Only one projected direction has nonzero mass in each of these
two blocks. Zero mass modes may be dropped from a spectral list. -/
def PureBlocks (t : Trial R) (m n : R) : Prop :=
  t.M.block t.chosen = [⟨t.a,m⟩] ∧ t.M.block t.Y = [⟨t.b,n⟩]

theorem pure_losses {t : Trial R} {m n : R} (h : t.PureBlocks m n) :
    t.M.loss t.chosen * t.a = m ∧ t.M.loss t.Y * t.b = n := by
  obtain ⟨p,q⟩ := h
  have ha := t.M.pos
  have hb := t.M.high
  simp only [Layer.loss, p, q, inverse, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Semiring.add_zero]
  exact ⟨Field.div_mul_cancel (by grind), Field.div_mul_cancel (by grind)⟩

/-- Means in the three-block construction with g=1. The energy of
the prefix is N(1-ε) and that of the competing block is Nab(1+ε).
The condition number, the sorting, and these two spectral lists are
the only facts required about that family. -/
def ThreeBlocks (family : Trial R → Prop) (K : R) : Prop :=
  ∀ ε : R, 0 < ε → 3*ε < 1 → ∃ t N, family t ∧ t.SortedBy t.M.scale ∧
    t.a + t.b = 2 ∧ t.b = t.a*K ∧ 0 < N ∧
    t.PureBlocks (N*(1-ε)) (N*(1+ε)*t.a*t.b)

private theorem compare {a b x y K C m n : R} (pb : 0 < b)
    (k : b = a*K) (first : x*a = m) (second : y*b = n) (bound : x ≤ C*y) :
    K*m ≤ C*n := by
  have test := OrderedRing.mul_le_mul_of_nonneg_right bound (le_of_lt pb)
  rw [← first, ← second]
  rw [k] at test ⊢
  grind

/-- Exact sharpness without a limit theorem. Any proposed smaller
constant is contradicted by a specific positive ε less than 1/3. -/
theorem sharp {family : Trial R → Prop} {K C : R} (hK : 1 ≤ K) (hC : 0 ≤ C)
    (available : ThreeBlocks family K) :
    Uniform family K C ↔ (K+1)^2 ≤ 4*C := by
  constructor
  · intro uni
    by_cases h : (K+1)^2 ≤ 4*C
    · exact h
    let d := (K+1)^2
    have pos : 0 < d := OrderedRing.sq_pos (by grind)
    have bad : 4*C < d := by unfold d; grind
    let ε := (d-4*C)/(4*d)
    have id : ε*(4*d) = d-4*C := Field.div_mul_cancel (by grind)
    have small : 3*ε < 1 := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < 4*d by grind)).mp
      grind
    have hp : 0 < ε := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0 < 4*d by grind)).mp
      grind
    obtain ⟨t,N,mem,sort,sum,k,pN,blocks⟩ := available ε hp small
    obtain ⟨f,g⟩ := pure_losses blocks
    have b := t.M.high
    have comp := compare (show 0 < t.b by grind) k f g (uni t mem (by grind) sort)
    have eq : d*t.a*t.b = 4*K := by
      have z : t.a*(K+1) = 2 := by grind
      change (K+1)^2*t.a*t.b = _
      rw [k]
      have r : (K+1)^2*t.a*(t.a*K) = (t.a*(K+1))^2*K := by grind
      rw [r,z]
      grind
    have main : d*(1-ε) ≤ 4*C*(1+ε) := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left
        (OrderedRing.mul_pos (show 0 < K by grind) pN)).mp
      have u := OrderedRing.mul_le_mul_of_nonneg_left comp (le_of_lt pos)
      have e : d*(C*(N*(1+ε)*t.a*t.b)) = C*N*(1+ε)*(d*t.a*t.b) := by grind
      rw [e,eq] at u
      grind
    have extra := OrderedRing.mul_nonneg (show 0 ≤ d-4*C by grind) (le_of_lt hp)
    grind
  · intro bound t _ cap sorted
    have top := (t.M.all_budgets cap sorted t.sub).2.2
    have nn := (t.M.trace_bounds t.sub).1
    have rhs := OrderedRing.mul_le_mul_of_nonneg_right bound nn
    unfold chosen
    grind

end Trial
end LatticeFiltration.NeuralSharpness
