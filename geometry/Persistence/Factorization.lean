import Persistence.MarkedLaw
import Persistence.Visit
import Persistence.ProductCount
import Persistence.GroupSplice

/-! CCXXIX §5.2. Independence on local clocks and factorization at
universally safe stages of an arbitrary Euclidean lattice. -/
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

open PrimeFlags (flags)
variable [Fact p.Prime]

/-- Every measured event depends only on the indicated local history,
in its own index-p steps. Arbitrary events on its canonical filtrations
are included by taking the preimage under the vertex operation. -/
def internalEvents (c : Chart M z.Domain) (B : z.Bases) (p : ℕ) [Fact p.Prime]
    (Q : ∀ i, List (Submodule ℤ (z.piece i)) → Prop) (ns : List (Submodule ℤ E)) :=
  ∃ w, Schedule (rankList z.width) w ∧ ∃ L : ChainTuple p z.width,
    (∀ i, Q i ((L i).val.map (realize (shapeMap (B i))))) ∧ z.fiber c w L ns

theorem independent (B : z.Bases) (p : ℕ) [Fact p.Prime]
    (c : Chart M z.Domain) (_rep : z.Represents B p c)
    (Q : ∀ i, List (Submodule ℤ (z.piece i)) → Prop) :
    ∃ (a : ℕ) (n : Fin d → ℕ),
      Count (z.internalEvents c B p Q) a ∧
      (∀ i, Count (fun ns => Walk (z.grade i) p (multiple p (z.grade i)) ns ∧ Q i ns) (n i)) ∧
      (a : ℚ) / flags p (finrank ℝ E) = ∏ i, ((n i : ℚ) / flags p (z.width i)) := by
  let P (i : Fin d) (L : FlagRepresentatives.Chain p (z.width i)) :=
    Q i (L.val.map (realize (shapeMap (B i))))
  obtain ⟨n,hn⟩ := count_chain_family (r:=z.width) (prime p) P
  obtain ⟨a,ha,prob⟩ := product_probability (prime p) P hn
  rw [z.dimension] at prob
  refine ⟨a,n,?_,fun i => (count_history (shapeChart (B i)) (prime p) (Q i) _).mpr
    (hn i),prob⟩
  apply ((transport_iff c _ _).mpr ha).congr
  intro ns
  constructor
  · rintro ⟨zs,⟨w,hw,L,ok,k⟩,rfl⟩
    exact ⟨w,hw,L,ok,zs,k,rfl⟩
  · rintro ⟨w,hw,L,ok,zs,k,rfl⟩
    exact ⟨zs,⟨w,hw,L,ok,k⟩,rfl⟩

def Guaranteed (p : ℕ) :=
  ∀ k, ⊥ < z.F k → z.F k < ⊤ → Real.logb 2 p < outgoing M (z.F k) - incoming M (z.F k)

theorem boundaries (old : ∀ k, Vertex M (z.F k)) (safe : z.Guaranteed p)
    {N : Submodule ℤ E} (b : Between M N p) (k) : Vertex N (z.F k) := by
  have := discrete_sub b.upper
  have := b.lattice
  rcases bot_le.eq_or_lt (b := z.F k) with e|lo
  · rw [← e]
    exact vertex_bot
  rcases le_top.eq_or_lt (a := z.F k) with e|hi
  · rw [e]
    exact vertex_top
  exact (persistence (old k) lo hi (Fact.out : p.Prime).pos).2.1.mpr (safe k lo hi) N b

def groupSurvival (B : z.Bases) (i : Fin d)
    (L : FlagRepresentatives.Chain p (z.width i)) :=
  ∀ k ≤ z.width i, ∀ U, Vertex (z.grade i) U →
    Vertex (realize (shapeMap (B i)) (state k L.val)) U

theorem splice_history (old : ∀ k, Vertex M (z.F k)) (safe : z.Guaranteed p)
    (B : z.Bases) (c : Chart M z.Domain) (rep : z.Represents B p c)
    {w} {L : ChainTuple p z.width} {zs : History p z.Domain}
    (hw : Schedule (rankList z.width) w) (h : joint w (point (prime p) L) zs) :
    (∀ t ≤ w.length, ∀ U, Vertex M U → Vertex (realize (flat c) (ambientState t zs)) U) ↔
      ∀ i, z.groupSurvival B i (L i) := by
  have one (t : ℕ) :
      (∀ U, Vertex M U → Vertex (realize (flat c) (ambientState t zs)) U) ↔
        ∀ (i : Fin d) U, Vertex (z.grade i) U →
          Vertex (realize (shapeMap (B i))
            (state ((w.reverse.take t).count i.val) (L i).val)) U := by
    have b := bounded c (ambientState t zs)
    have := discrete_sub b.upper
    have := b.lattice
    rw [z.group_splice old (z.boundaries old safe b)]
    apply forall_congr'
    intro i
    rw [rep _ i,joint_state (prime p) hw h]
  constructor
  · intro retained i k hk
    obtain ⟨t,ht,e⟩ := visit hw i k hk
    subst k
    exact (one t).mp (retained t ht) i
  · intro ok t _
    exact (one t).mpr fun i => ok i _ (prefix_bound hw i t)

/-- The marked cuts can be any sublist of guaranteed old vertices,
including just the two ends. All intermediate canonical spans inside
each group are computed from its actual projected metric. -/
theorem factorization (old : ∀ k, Vertex M (z.F k)) (safe : z.Guaranteed p) :
    ∃ (a : ℕ) (n : Fin d → ℕ), Count (survivors M p) a ∧
      (∀ i, Count (survivors (z.grade i) p) (n i)) ∧
      (a : ℚ) / flags p (finrank ℝ E) = ∏ i, ((n i : ℚ) / flags p (z.width i)) := by
  obtain ⟨c,rep⟩ := z.represents z.basis p
  let P := z.groupSurvival (p:=p) z.basis
  obtain ⟨n,hn⟩ := count_chain_family (r:=z.width) (prime p) P
  obtain ⟨a,ha,prob⟩ := product_probability (prime p) P hn
  rw [z.dimension] at prob
  refine ⟨a,n,?_,?_,prob⟩
  · exact (count_ambient c (prime p) (fun N => ∀ U, Vertex M U → Vertex N U)
      (fun _ L => ∀ i, P i (L i)) (fun _ _ _ => z.splice_history old safe z.basis c rep) a).mpr ha
  · intro i
    exact (count_grade (shapeChart (z.basis i)) (prime p)
      (fun N => ∀ U, Vertex (z.grade i) U → Vertex N U) (n i)).mpr (hn i)

end Persistence.Profile
