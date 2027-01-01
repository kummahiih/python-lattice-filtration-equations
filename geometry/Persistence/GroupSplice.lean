import Persistence.StageLaw

/-!
CCXXIX §5.2. When marked group boundaries survive, all original
vertices survive iff all vertices inside each projected group do.
The two tests use exactly the same metric subspaces for both lattices.
-/
noncomputable section
namespace Persistence
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] {d : ℕ}

/-- A subspace in the intrinsic Euclidean block lifts by adjoining
the lower cut to its image in the ambient space. -/
theorem vertex_onBlock_lift {A B : Submodule ℝ E}
    (a : Vertex M A) (b : Vertex M B) (ab : A ≤ B)
    (U : Submodule ℝ (block A B)) :
    Vertex (onBlock M A B) U ↔ Vertex M (A ⊔ U.map (block A B).subtype) := by
  have le : U.map (block A B).subtype ≤ block A B := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hi := sup_le ab (le.trans (show block A B ≤ B from inf_le_left))
  rw [splice a b le_sup_left hi,block_lift (le.trans (show block A B ≤ Aᗮ from inf_le_right))]
  simp only [Vertex,onBlock_support a.choose_spec.choose_spec.2.1.1 ab]

/-- Pull a span between certified cuts back to the intrinsic grade. -/
theorem vertex_onBlock_restrict {A B T : Submodule ℝ E}
    (a : Vertex M A) (b : Vertex M B) (at' : A ≤ T) (tb : T ≤ B) :
    Vertex M T ↔ Vertex (onBlock M A B) ((block A T).comap (block A B).subtype) := by
  rw [vertex_onBlock_lift a b (at'.trans tb),map_comap_subtype,
    inf_eq_right.mpr (block_mono tb),lift_block at']

namespace Profile

/-- The marked profile may be a strict subflag of the original
canonical flag. In rank zero the base of the induction suffices. -/
theorem group_splice (z : Profile M d)
    (hM : ∀ i, Vertex M (z.F i)) (hN : ∀ i, Vertex N (z.F i)) :
    (∀ U, Vertex M U → Vertex N U) ↔
      ∀ (i : Fin d) U, Vertex (z.grade i) U →
        Vertex (onBlock N (z.F i.castSucc) (z.F i.succ)) U := by
  constructor
  · intro survive i U h
    exact (vertex_onBlock_lift (hN _) (hN _) (z.step i).le U).mpr
      (survive _ ((vertex_onBlock_lift (hM _) (hM _) (z.step i).le U).mp h))
  · intro tests U h
    have upto (k : Fin (d+1)) (bound : U ≤ z.F k) : Vertex N U := by
      induction k using Fin.induction with
      | zero =>
        rw [z.first] at bound
        rw [le_bot_iff.mp bound]
        exact vertex_bot
      | succ i ih =>
        rcases h.chain (hM i.castSucc) with lo|lo
        · exact ih lo
        · exact (vertex_onBlock_restrict (hN _) (hN _) lo bound).mpr
            (tests i _ ((vertex_onBlock_restrict (hM _) (hM _) lo bound).mp h))
    exact upto (Fin.last d) (by rw [z.last]; exact le_top)

end Profile
end Persistence
