import Persistence.AmbientTests
import Persistence.Endpoints

/-!
CCXXIX §5.3. On each actual grade history the two extremal slopes
increase weakly. A full traversal ends at the prime multiple, so both
slopes have undergone the same total shift even when the marked grade
contains interior vertices.
-/
noncomputable section
namespace Persistence.Profile
open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {d p n : ℕ}
    (z : Profile M d) [Fact p.Prime]

def localGrade (L : ChainTuple p z.width) (i : Fin d) (k : ℕ) : Submodule ℤ (z.piece i) :=
  realize (shapeMap (z.basis i)) (state k (L i).val)

def alpha (L : ChainTuple p z.width) (i : Fin d) (k : ℕ) :=
  incoming (z.localGrade L i k) ⊤

def beta (L : ChainTuple p z.width) (i : Fin d) (k : ℕ) :=
  outgoing (z.localGrade L i k) ⊥

private theorem image_state (A : Mat p n) (k : ℕ) :
    PrimeFlags.image (state k (chainOf A).val) = kernel A k :=
  PrimeFlags.space_ext fun x => Iff.of_eq (congrFun (congrFun (read_matrix A) k) x)

private theorem state_ends (C : Chain p n) :
    state 0 C.val = PrimeFlags.top p (Fin n) ∧ state n C.val = PrimeFlags.bottom p (Fin n) := by
  obtain ⟨A,rfl⟩ := all_chains (prime p) C
  have inj : Function.Injective (PrimeFlags.image (p:=p) (I:=Fin n)) :=
    Function.LeftInverse.injective PrimeFlags.preimage_image
  constructor
  · apply inj
    rw [image_state,kernel_full,PrimeFlags.image_top]
  · apply inj
    rw [image_state,kernel_empty A n le_rfl,PrimeFlags.image_bottom]

private theorem state_anti (C : Chain p n) {a b : ℕ} (ab : a ≤ b) :
    PrimeFlags.Incl (state b C.val) (state a C.val) := by
  obtain ⟨A,rfl⟩ := all_chains (prime p) C
  intro x hx
  rw [← PrimeFlags.reduce_mem,image_state] at hx ⊢
  exact fun j hj => hx j (Nat.lt_of_lt_of_le hj ab)

theorem localGrade_zero (L : ChainTuple p z.width) (i : Fin d) :
    z.localGrade L i 0 = z.grade i := by
  rw [localGrade,(state_ends (L i)).1]
  apply le_antisymm
  · rintro _ ⟨x,_,rfl⟩
    exact (shapeChart (z.basis i) x).property
  · intro x hx
    obtain ⟨w,hw⟩ := Packing.onto (shapeChart (z.basis i)) x hx
    exact ⟨w,trivial,hw⟩

theorem localGrade_final (L : ChainTuple p z.width) (i : Fin d) :
    z.localGrade L i (z.width i) = Split.multiple p (z.grade i) := by
  rw [localGrade,(state_ends (L i)).2]
  exact realize_bottom (shapeChart (z.basis i))

theorem localGrade_between (L : ChainTuple p z.width) (i : Fin d) {a b : ℕ} (ab : a ≤ b) :
    Between (z.localGrade L i a) (z.localGrade L i b) p := by
  have lo := observed_between (z.basis i) (L i) a
  have hi := observed_between (z.basis i) (L i) b
  refine ⟨hi.pos,fun x hx => hi.lower x (lo.upper hx),?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,state_anti (L i) ab hv,rfl⟩

private theorem local_bounds (L : ChainTuple p z.width) (i : Fin d) {a b : ℕ} (ab : a ≤ b) :
    z.alpha L i a ≤ z.alpha L i b ∧ z.beta L i a ≤ z.beta L i b ∧
    ((∀ x ∈ z.localGrade L i b, ∃ y ∈ z.localGrade L i a, x = p • y) →
      z.alpha L i b = z.alpha L i a + Real.logb 2 p ∧
      z.beta L i b = z.beta L i a + Real.logb 2 p) := by
  have h : Between (z.grade i) (z.localGrade L i a) p := observed_between (z.basis i) (L i) a
  have := discrete_sub h.upper
  have := h.lattice
  have e := endpoints (z.localGrade_between L i ab) full_bot full_top (z.positive i)
  simp only [lastSlope,firstSlope,bot_le,le_top,and_true] at e
  exact ⟨e.1,e.2.1,e.2.2.2.2⟩

theorem alpha_mono (L : ChainTuple p z.width) (i : Fin d) (a b : ℕ)
    (ab : a ≤ b) (_hb : b ≤ z.width i) : z.alpha L i a ≤ z.alpha L i b :=
  (z.local_bounds L i ab).1

theorem beta_mono (L : ChainTuple p z.width) (i : Fin d) (a b : ℕ)
    (ab : a ≤ b) (_hb : b ≤ z.width i) : z.beta L i a ≤ z.beta L i b :=
  (z.local_bounds L i ab).2.1

private theorem common_shift (L : ChainTuple p z.width) (i : Fin d) :
    z.alpha L i (z.width i) = z.alpha L i 0 + Real.logb 2 p ∧
    z.beta L i (z.width i) = z.beta L i 0 + Real.logb 2 p := by
  apply (z.local_bounds L i (Nat.zero_le (z.width i))).2.2
  rw [z.localGrade_zero,z.localGrade_final]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,rfl⟩

theorem alpha_final (L : ChainTuple p z.width) (i : Fin d) :
    z.alpha L i (z.width i) = z.alpha L i 0 + Real.logb 2 p :=
  (z.common_shift L i).1

theorem beta_final (L : ChainTuple p z.width) (i : Fin d) :
    z.beta L i (z.width i) = z.beta L i 0 + Real.logb 2 p :=
  (z.common_shift L i).2

theorem initial (L : ChainTuple p z.width) (old : ∀ k, Vertex M (z.F k))
    (i j : Fin d) (adj : j.val = i.val+1) : z.alpha L i 0 < z.beta L j 0 := by
  have strict := (indexed_boundary_tests z.F z.mono z.first z.last z.full).mp old i j adj
  rw [last_onBlock (z.full _) (z.full _) (z.step i),
    first_onBlock (z.full _) (z.full _) (z.step j)] at strict
  rw [alpha,beta,z.localGrade_zero,z.localGrade_zero]
  exact strict

end Persistence.Profile
