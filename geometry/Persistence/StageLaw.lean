import Persistence.Tower
import Persistence.ScaleBasis
import Persistence.IndexedFlag
import Persistence.HistoryTransport
import Persistence.Maxima

/-! Transfer from an ambient Euclidean lattice to its intrinsic
normalized canonical grades, with one chart for every chain. -/
noncomputable section
namespace Persistence
open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open scoped TensorProduct
set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {d p : ℕ}

/-- The marked flag including endpoints. Blocks may have internal vertices. -/
structure Profile (M : Submodule ℤ E) (d : ℕ) where
  F : Fin (d+1) → Submodule ℝ E
  mono : StrictMono F
  first : F 0 = ⊥
  last : F (Fin.last d) = ⊤
  full : ∀ k, Full M (F k)

namespace Profile
variable (z : Profile M d)

def Exact := ∀ U, Vertex M U ↔ ∃ k, z.F k = U

theorem vertex (h : z.Exact) (k) : Vertex M (z.F k) := (h _).mpr ⟨k,rfl⟩

theorem step (i : Fin d) : z.F i.castSucc < z.F i.succ :=
  z.mono Fin.castSucc_lt_succ

abbrev piece (i : Fin d) := block (z.F i.castSucc) (z.F i.succ)

def grade (i : Fin d) : Submodule ℤ (z.piece i) :=
  onBlock M (z.F i.castSucc) (z.F i.succ)

instance grade_disc (i : Fin d) : DiscreteTopology (z.grade i) :=
  onBlock_discrete (z.full _) _

instance grade_lattice (i : Fin d) : IsZLattice ℝ (z.grade i) :=
  onBlock_lattice (z.full _) (z.full _) (z.step i).le

theorem positive (i) : (⊥ : Submodule ℝ (z.piece i)) < ⊤ := block_nonzero (z.step i)

abbrev width (i : Fin d) := finrank ℝ (z.piece i)

theorem width_pos (i) : 0 < z.width i := by
  simpa only [finrank_bot,finrank_top] using finrank_lt_finrank_of_lt (z.positive i)

abbrev normalized (i) := shape (z.grade i)

theorem semistable (h : z.Exact) (i) : Adaptation.Normalized (z.normalized i) :=
  normalized_shape ((onBlock_semistable (z.full _) (z.full _) (z.step i).le).mpr
    (indexed_semistable z.F z.mono z.first z.last z.full h i)) (z.width_pos i)

def mean (i : Fin d) := slope M (z.F i.castSucc) (z.F i.succ)

theorem increasing (h : z.Exact) : StrictMono z.mean :=
  indexed_strictMono z.F z.mono z.first z.last z.full (z.vertex h)

def gap (i : Fin d) := if h : i.val + 1 < d then z.mean ⟨i.val + 1,h⟩ - z.mean i else 0

theorem gap_at (i j : Fin d) (adj : j.val = i.val + 1) :
    z.gap i = z.mean j - z.mean i := by
  unfold gap
  have b : i.val + 1 < d := by omega
  rw [dite_eq_left b,show (⟨i.val+1,b⟩ : Fin d) = j from Fin.ext adj.symm]

def basis (i) : Basis (Fin (z.width i)) ℤ (z.normalized i) :=
  finBasisOfFinrankEq ℤ _ (ZLattice.rank ℝ (z.normalized i))

theorem exists_profile (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] :
    ∃ (d : ℕ) (z : Profile M d), z.Exact := by
  obtain ⟨d,F,mono,first,last,full,canonical⟩ := exists_indexed_canonical M
  exact ⟨d,⟨F,mono,first,last,full⟩,canonical⟩

open PrimeFlags (Blocks rankList joint point Schedule Intermediate History ChainTuple Count)

abbrev Domain := Blocks (rankList z.width)

abbrev Bases := ∀ i, Basis (Fin (z.width i)) ℤ (z.normalized i)

variable (B : z.Bases)

def Represents (p : ℕ) (c : Chart M z.Domain) :=
  ∀ S : Intermediate p z.Domain, ∀ i : Fin d,
    onBlock (realize (flat c) S) (z.F i.castSucc) (z.F i.succ) =
      realize (shapeMap (B i)) (onGrade z.width S i)

theorem represents (p : ℕ) : ∃ c, z.Represents B p c :=
  Packing.whole (M:=M) p z.F z.mono.monotone z.first z.last z.width
    (fun i => shapeChart (B i))

variable [Fact p.Prime]

theorem bounded {I : Type} (c : Chart M I) (S : Intermediate p I) :
    Between M (realize (flat c) S) p := by
  refine ⟨(Fact.out : p.Prime).pos,?_,?_⟩
  · intro x hx
    obtain ⟨w,rfl⟩ := Packing.onto c x hx
    rw [← map_nsmul,mem_realize_apply (flat_inj c)]
    have e : PrimeFlags.mul (p : ℤ) w = p • w := by
      funext i; simp [PrimeFlags.mul]
    rw [← e]
    exact S.multiples w
  · rintro _ ⟨w,_,rfl⟩
    exact (c w).property

theorem localized (c : Chart M z.Domain) (S : Intermediate p z.Domain)
    (i : Fin d) (L : FlagRepresentatives.Chain p (z.width i)) (k : ℕ)
    (rep : z.Represents B p c) (obs : onGrade z.width S i = state k L.val) :
    lastSlope (realize (flat c) S) (z.F i.castSucc) (z.F i.succ) =
      incoming (preimageGrade (residualSpace (chart B p i) (observe (prime p) L) k)) ⊤ +
        z.mean i ∧
    firstSlope (realize (flat c) S) (z.F i.castSucc) (z.F i.succ) =
      outgoing (preimageGrade (residualSpace (chart B p i) (observe (prime p) L) k)) ⊥ +
        z.mean i := by
  have b := bounded c S
  have := discrete_sub b.upper
  have := b.lattice
  have e : slope (z.grade i) ⊥ ⊤ = z.mean i :=
    onBlock_mean (z.full _) (z.full _) (z.step i).le
  rw [last_onBlock (b.full.mp (z.full _)) (b.full.mp (z.full _)) (z.step i),
    first_onBlock (b.full.mp (z.full _)) (b.full.mp (z.full _)) (z.step i),rep S i,obs,← e]
  exact ⟨observed_incoming (B i) L k (z.width_pos i),
    observed_outgoing (B i) L k (z.width_pos i)⟩

theorem at_cut (c : Chart M z.Domain) (rep : z.Represents B p c)
    {w : List ℕ} {L : ChainTuple p z.width} {zs : History p z.Domain}
    (hw : Schedule (rankList z.width) w) (h : joint w (point (prime p) L) zs) (t : ℕ)
    (i j : Fin d) (adj : j.val = i.val + 1) :
    lastSlope (realize (flat c) (ambientState t zs)) (z.F i.castSucc) (z.F i.succ) <
      firstSlope (realize (flat c) (ambientState t zs)) (z.F j.castSucc) (z.F j.succ) ↔
    separated z.normalized (chart B p) z.gap (history (prime p) L) i j
      ((w.reverse.take t).count i.val) ((w.reverse.take t).count j.val) := by
  have e (i : Fin d) := z.localized B c _ i (L i) _ rep (joint_state (prime p) hw h t i)
  rw [(e i).1,(e j).2,separated,z.gap_at i j adj]
  unfold history
  constructor <;> intro le <;> linarith

theorem at_prefix (c : Chart M z.Domain) (rep : z.Represents B p c)
    {w : List ℕ} {L : ChainTuple p z.width} {zs : History p z.Domain}
    (hw : Schedule (rankList z.width) w) (h : joint w (point (prime p) L) zs) (t : ℕ) :
    (∀ k, Vertex (realize (flat c) (ambientState t zs)) (z.F k)) ↔
      ∀ i j : Fin d, j.val = i.val + 1 →
        separated z.normalized (chart B p) z.gap (history (prime p) L) i j
          ((w.reverse.take t).count i.val) ((w.reverse.take t).count j.val) := by
  have b := bounded c (ambientState t zs)
  have := discrete_sub b.upper
  have := b.lattice
  rw [indexed_boundary_tests z.F z.mono z.first z.last (fun i => b.full.mp (z.full i))]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro adj
  exact z.at_cut B c rep hw h t i j adj

/-- Insertion words list the states upwards. The descent from M reads
the same word backwards. -/
def passes (p : ℕ) [Fact p.Prime] (w : List ℕ) (L : ChainTuple p z.width) :=
  survives z.normalized (chart B p) z.gap (fun _ => True) w.reverse (history (prime p) L)

theorem all_prefixes (c : Chart M z.Domain) (rep : z.Represents B p c)
    {w : List ℕ} {L : ChainTuple p z.width} {zs : History p z.Domain}
    (hw : Schedule (rankList z.width) w) (h : joint w (point (prime p) L) zs) :
    (∀ t ≤ w.length, ∀ k, Vertex (realize (flat c) (ambientState t zs)) (z.F k)) ↔
      z.passes B p w L := by
  constructor
  · intro retained i j a b test _ _
    obtain ⟨_,adj,t,ht,rfl,rfl⟩ := test
    rw [List.length_reverse] at ht
    exact (z.at_prefix B c rep hw h t).mp (retained t ht) i j adj
  · intro success t ht
    apply (z.at_prefix B c rep hw h t).mpr
    intro i j adj
    exact success i j _ _ ⟨trivial,adj,t,by simpa using ht,rfl,rfl⟩
      (prefix_bound hw i t) (prefix_bound hw j t)

open Split (Walk multiple)

/-- Retention of the marked spans on a genuine chain of index-p inclusions. -/
def retained (p : ℕ) (ns : List (Submodule ℤ E)) :=
  Walk M p (multiple p M) ns ∧ ∀ N ∈ multiple p M :: ns, ∀ k, Vertex N (z.F k)

theorem count_retained (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Count (z.retained p) n ↔ Count (PrimeFlags.AmbientEvent (prime p) (z.passes B p)) n := by
  obtain ⟨c,rep⟩ := z.represents B p
  exact count_ambient c (prime p) (fun N => ∀ k, Vertex N (z.F k))
    (z.passes B p) (fun _ _ _ => z.all_prefixes B c rep) n

theorem total (p : ℕ) [Fact p.Prime] :
    Count (Walk M p (multiple p M)) (PrimeFlags.flags p (rankList z.width).sum) := by
  obtain ⟨c,_⟩ := z.represents z.basis p
  exact count_walks c (prime p)

/-- The all-vertices event has no chosen flag, coordinates or price data. -/
def survivors (M : Submodule ℤ E) (p : ℕ) (ns : List (Submodule ℤ E)) :=
  Walk M p (multiple p M) ns ∧ ∀ N ∈ multiple p M :: ns, ∀ U, Vertex M U → Vertex N U

theorem all_vertices (h : z.Exact) (p : ℕ) : survivors M p = z.retained p := by
  funext ns
  apply propext
  refine and_congr_right (fun _ => ⟨fun a N hn k => a N hn _ (z.vertex h k),?_⟩)
  intro a N hn U hu
  obtain ⟨k,rfl⟩ := (h U).mp hu
  exact a N hn k

theorem count_survivors (h : z.Exact) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Count (survivors M p) n ↔
      Count (event z.normalized (chart B p) z.gap (fun _ => True)) n := by
  rw [z.all_vertices h p]
  exact z.count_retained B p n

end Profile
end Persistence
