import Persistence.DropEndpoints
import Persistence.Precedence
import Persistence.MarkedLaw

/-! CCXXIX §5.3. Precedence and weighted recurrence using the genuine
modified grade endpoints on an arbitrarily marked canonical subflag. -/
noncomputable section
namespace Persistence.Profile

open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (Blocks rankList joint point Schedule Intermediate History ChainTuple Count)
open Split (Walk multiple)
set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {d p : ℕ}
    (z : Profile M d)

open PrimeFlags (endpointTest rankAt Precedes Drop Extension wordMass)
variable [Fact p.Prime] (old : ∀ k, Vertex M (z.F k)) (L : ChainTuple p z.width)

def table (old : ∀ k, Vertex M (z.F k)) (L : ChainTuple p z.width) :=
  z.geometricTable (z.alpha L) (z.beta L) (Real.logb 2 p)
    (z.alpha_mono L) (z.beta_mono L) (z.initial L old) (z.alpha_final L) (z.beta_final L)

theorem table_iff (c : Chart M z.Domain) (rep : z.Represents z.basis p c)
    {w ns} (hw : Schedule (rankList z.width) w) (a : z.fiber c w L ns) :
    z.retained p ns ↔ PrimeFlags.passes (endpointTest (z.table old L)) w := by
  have valid := (z.coverage c p ns).mpr ⟨w,hw,L,a⟩
  obtain ⟨zs,h,rfl⟩ := a
  rw [retained,and_iff_right valid,states_iff,joint_length (prime p) hw h,table,test_criterion]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  have b := bounded c (ambientState t zs)
  have := discrete_sub b.upper
  have := b.lattice
  have full (k) := b.full.mp (z.full k)
  rw [indexed_boundary_tests z.F z.mono z.first z.last full]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  rw [last_onBlock (full _) (full _) (z.step i),first_onBlock (full _) (full _) (z.step j),
    rep _ i,rep _ j,joint_state (prime p) hw h,joint_state (prime p) hw h]
  rfl

include old in
theorem extensions (c : Chart M z.Domain) (rep : z.Represents z.basis p c) :
    ∃ q : ℕ → ℕ → ℕ,
      (∀ i j : Fin d, j.val = i.val + 1 → ∀ a ≤ z.width i,
        q i.val a ≤ z.width j ∧
        ∀ b ≤ z.width j, z.alpha L i a < z.beta L j b ↔ q i.val a ≤ b) ∧
      (∀ x : Drop (rankList z.width), ¬ Precedes q x x) ∧
      ∀ w ns, Schedule (rankList z.width) w → z.fiber c w L ns →
        (z.retained p ns ↔ Extension (rankList z.width) q w) := by
  obtain ⟨q,bound,acyclic,iff⟩ := PrimeFlags.linear_extensions (z.table old L)
  refine ⟨q,?_,acyclic,fun w ns hw a => (z.table_iff old L c rep hw a).trans (iff w hw)⟩
  intro i j adj a ha
  have h := bound i.val (by rw [rankList_length]; omega) a (by rw [rank_entry]; exact ha)
  rw [← adj,rank_entry] at h
  simpa only [table,geometricTable_last,geometricTable_first] using h

/-- Count survivors over the specified tuple, including all skew lifts. -/
theorem weighted_survivors (c : Chart M z.Domain) (rep : z.Represents z.basis p c) :
    Count (fun ns => z.retained p ns ∧ ∃ w, Schedule (rankList z.width) w ∧ z.fiber c w L ns)
      (wordMass p (rankList z.width) (endpointTest (z.table old L))
        (rankList z.width).sum (rankAt (rankList z.width))) := by
  have h := PrimeFlags.weighted_recurrence (prime p) (point (prime p) L)
    (endpointTest (z.table old L))
  rw [PrimeFlags.point_count,one_mul] at h
  apply ((transport_iff c _ _).mpr h).congr
  intro ns
  constructor
  · rintro ⟨zs,⟨w,hw,pass,k⟩,rfl⟩
    exact ⟨(z.table_iff old L c rep hw ⟨zs,k,rfl⟩).mpr pass,w,hw,zs,k,rfl⟩
  · rintro ⟨ok,w,hw,a⟩
    have pass := (z.table_iff old L c rep hw a).mp ok
    obtain ⟨zs,k,rfl⟩ := a
    exact ⟨zs,⟨w,hw,pass,k⟩,rfl⟩

end Persistence.Profile
