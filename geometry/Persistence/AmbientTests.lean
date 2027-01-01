import Persistence.StageLaw
import Persistence.DropSafe

/-! Local endpoint tests on actual walks. The block flag is kept
fixed when omitting individual comparisons. -/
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

def Tests (selected : Fin d → Prop) (N : Submodule ℤ E) :=
  ∀ i j : Fin d, selected i → j.val = i.val + 1 →
    lastSlope N (z.F i.castSucc) (z.F i.succ) < firstSlope N (z.F j.castSucc) (z.F j.succ)

def tested (p : ℕ) (selected : Fin d → Prop) (ns : List (Submodule ℤ E)) :=
  Walk M p (multiple p M) ns ∧ ∀ N ∈ multiple p M :: ns, z.Tests selected N

variable [Fact p.Prime]

theorem local_prefixes (B : z.Bases) (c : Chart M z.Domain) (rep : z.Represents B p c)
    {w : List ℕ} {L : ChainTuple p z.width} {zs : History p z.Domain}
    (hw : Schedule (rankList z.width) w) (h : joint w (point (prime p) L) zs)
    (selected : Fin d → Prop) :
    (∀ t ≤ w.length, z.Tests selected (realize (flat c) (ambientState t zs))) ↔
      survives z.normalized (chart B p) z.gap selected w.reverse (history (prime p) L) := by
  constructor
  · intro retained i j a b test _ _
    obtain ⟨sel,adj,t,ht,rfl,rfl⟩ := test
    rw [List.length_reverse] at ht
    exact (z.at_cut B c rep hw h t i j adj).mp (retained t ht i j sel adj)
  · intro success t ht i j sel adj
    apply (z.at_cut B c rep hw h t i j adj).mpr
    exact success i j _ _ ⟨sel,adj,t,by simpa using ht,rfl,rfl⟩
      (prefix_bound hw i t) (prefix_bound hw j t)

theorem count_tested (B : z.Bases) (p : ℕ) [Fact p.Prime] (selected : Fin d → Prop) (n : ℕ) :
    Count (z.tested p selected) n ↔ Count (event z.normalized (chart B p) z.gap selected) n := by
  obtain ⟨c,rep⟩ := z.represents B p
  exact count_ambient c (prime p) (z.Tests selected)
    (fun w L => survives z.normalized (chart B p) z.gap selected w.reverse (history (prime p) L))
    (fun _ _ _ hw h => z.local_prefixes B c rep hw h selected) n

theorem count_vulnerable (h : z.Exact) (B : z.Bases) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Count (survivors M p) n ↔
      Count (event z.normalized (chart B p) z.gap (vulnerable p z.gap)) n := by
  rw [z.count_survivors B h p n,event_vulnerable (z.semistable h) z.positive]

theorem qualifies (h : z.Exact) (cut : Cutoff p z.width z.gap) :
    Qualifies p z.width (vulnerable p z.gap) z.gap := by
  apply qualifies_vulnerable _ cut
  intro i j adj
  rw [z.gap_at i j adj]
  exact sub_pos.mpr (z.increasing h (by omega))

theorem sum_rank {k : ℕ} (F : Fin (k+1) → Submodule ℝ E) (mono : Monotone F) :
    (rankList (fun i : Fin k => finrank ℝ (block (F i.castSucc) (F i.succ)))).sum +
      finrank ℝ (F 0) = finrank ℝ (F (Fin.last k)) := by
  induction k with
  | zero => simp [rankList,Fin.last]
  | succ k ih =>
    let G : Fin (k+1) → Submodule ℝ E := fun i => F i.succ
    have e := ih G (fun _ _ le => mono (Fin.succ_le_succ_iff.mpr le))
    have step : finrank ℝ (block (F 0) (G 0)) + finrank ℝ (F 0) = finrank ℝ (G 0) :=
      block_rank (mono (Fin.castSucc_le_succ (0 : Fin (k+1))))
    rw [rankList,List.sum_cons]
    change (finrank ℝ (block (F 0) (G 0)) +
      (rankList (fun i : Fin k => finrank ℝ (block (G i.castSucc) (G i.succ)))).sum) +
      finrank ℝ (F 0) = finrank ℝ (G (Fin.last k))
    rw [add_comm (finrank ℝ (block _ _)),add_assoc,step]
    exact e

theorem dimension : (rankList z.width).sum = finrank ℝ E := by
  have e := sum_rank z.F z.mono.monotone
  rw [z.first,z.last,finrank_bot,finrank_top,add_zero] at e
  exact e

/-- All full lattices in E have the same positive denominator. -/
theorem total_walks (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (p : ℕ) [Fact p.Prime] :
    Count (Walk M p (multiple p M)) (PrimeFlags.flags p (finrank ℝ E)) := by
  obtain ⟨d,y,_⟩ := exists_profile M
  rw [← y.dimension]
  exact y.total p

end Persistence.Profile
