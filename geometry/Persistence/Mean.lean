import Persistence.Extensions

/-!
CCXXIX §6. A drop in a projected grade adds exactly one log prime
to the cost of the whole grade. This computes the mean test on the
deletion counts, independently of the shape or the internal flag.
-/
noncomputable section
namespace Persistence.Profile

open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple Schedule rankList Count)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {d p n k : ℕ} (z : Profile M d) [Fact p.Prime]

/-- At time k the remaining path back to the full group has exactly
k steps. This includes the first and last states. -/
theorem state_index (C : Chain p n) (hk : k ≤ n) :
    PrimeFlags.Index (state k C.val) (PrimeFlags.top p (Fin n)) (p ^ k) := by
  obtain ⟨A,rfl⟩ := all_chains (prime p) C
  have eq : PrimeFlags.image (state k (chainOf A).val) = kernel A k :=
    PrimeFlags.space_ext fun x => Iff.of_eq (congrFun (congrFun (read_matrix A) k) x)
  have path : PrimeFlags.Path (state k (chainOf A).val)
      ((levels A k).map PrimeFlags.preimage) := by
    rw [← PrimeFlags.path_image,eq,List.map_map]
    simpa [Function.comp_def] using path_levels A k hk
  simpa only [List.length_map,length_levels] using PrimeFlags.path_index path

omit [DiscreteTopology M] [IsZLattice ℝ M] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] in
private theorem top_index (N : Submodule ℤ E) :
    (slice N ⊤).toAddSubgroup.relIndex (slice M ⊤).toAddSubgroup =
      N.toAddSubgroup.relIndex M.toAddSubgroup := by
  let f := (⊤ : Submodule ℝ E).subtype.toAddMonoidHom
  have eq : (slice M ⊤).toAddSubgroup.map f = M.toAddSubgroup := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun hx => ⟨⟨x,mem_top⟩,hx,rfl⟩⟩
  exact (AddSubgroup.relIndex_comap N.toAddSubgroup f _).trans (by rw [eq])

theorem localGrade_index (L : ChainTuple p z.width) (i : Fin d) (hk : k ≤ z.width i) :
    (z.localGrade L i k).toAddSubgroup.relIndex (z.grade i).toAddSubgroup = p ^ k := by
  have h := (index_iff_relIndex (flat_inj (shapeChart (z.basis i)))
    (pow_pos (Fact.out : p.Prime).pos k)).mp (state_index (L i) hk)
  have e : realize (flat (shapeChart (z.basis i))) (PrimeFlags.top p (Fin (z.width i))) =
      z.grade i := by
    apply le_antisymm
    · rintro _ ⟨x,_,rfl⟩
      exact (shapeChart (z.basis i) x).property
    intro x hx
    obtain ⟨u,hu⟩ := Packing.onto (shapeChart (z.basis i)) x hx
    exact ⟨u,trivial,hu⟩
  rw [e] at h
  exact h.2

/-- Base-two mean slope after k local deletions. -/
def meanAt (p : ℕ) (i : Fin d) (k : ℕ) : ℝ :=
  z.mean i + k / (z.width i : ℝ) * Real.logb 2 p

theorem localGrade_mean (L : ChainTuple p z.width) (i : Fin d) (hk : k ≤ z.width i) :
    slope (z.localGrade L i k) ⊥ ⊤ = z.meanAt p i k := by
  have b : Between (z.grade i) (z.localGrade L i k) p := observed_between (z.basis i) (L i) k
  have := discrete_sub b.upper
  have := b.lattice
  have e := Adaptation.cost_index b.upper full_top full_top
  rw [top_index,z.localGrade_index L i hk,Nat.cast_pow,Real.logb_pow] at e
  have m : slope (z.grade i) ⊥ ⊤ = z.mean i :=
    onBlock_mean (z.full _) (z.full _) (z.step i).le
  rw [meanAt,← m,slope,slope,cost_bot,cost_bot,sub_zero,sub_zero,sub_eq_iff_eq_add.mp e]
  simp only [dim,finrank_bot,finrank_top,Nat.cast_zero,sub_zero,width]
  ring

theorem bracket (L : ChainTuple p z.width) (i : Fin d) (hk : k ≤ z.width i) :
    z.beta L i k ≤ z.meanAt p i k ∧ z.meanAt p i k ≤ z.alpha L i k := by
  have b : Between (z.grade i) (z.localGrade L i k) p := observed_between (z.basis i) (L i) k
  have := discrete_sub b.upper
  have := b.lattice
  have h := mean_bounds (M := z.localGrade L i k) full_bot full_top (z.positive i)
  rw [z.localGrade_mean L i hk] at h
  simp only [lastSlope,firstSlope,bot_le,le_top,and_true] at h
  exact h

/-- The order on all adjacent projected endpoints in the *unscaled*
grades. A stored word is in ascending order. -/
def ordered (w : List ℕ) (L : ChainTuple p z.width) : Prop :=
  ∀ t ≤ w.length, ∀ i j : Fin d, j.val = i.val + 1 →
    z.alpha L i ((w.reverse.take t).count i.val) < z.beta L j ((w.reverse.take t).count j.val)

theorem ordered_count (old : ∀ i, Vertex M (z.F i)) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Count (z.retained p) n ↔ Count (PrimeFlags.AmbientEvent (prime p) z.ordered) n := by
  obtain ⟨c,rep⟩ := z.represents z.basis p
  apply count_ambient c (prime p) (fun N => ∀ k, Vertex N (z.F k))
  intro w L zs hw h
  have walk := (z.coverage c p _).mpr ⟨w,hw,L,zs,h,rfl⟩
  have e := z.table_iff old L c rep hw ⟨zs,h,rfl⟩
  rw [retained,and_iff_right walk,states_iff,joint_length (prime p) hw h,table,test_criterion] at e
  exact e

/-- The relaxation depends only on the deletion word, so the two
flags of a tested pair need not be enumerated to count its mass. -/
def meanPass (p : ℕ) (w : List ℕ) : Prop :=
  ∀ t ≤ w.length, ∀ i j : Fin d, j.val = i.val + 1 →
    z.meanAt p i ((w.reverse.take t).count i.val) <
      z.meanAt p j ((w.reverse.take t).count j.val)

theorem ordered_mean {w : List ℕ} (hw : Schedule (rankList z.width) w)
    (L : ChainTuple p z.width) (pass : z.ordered w L) : z.meanPass p w := by
  intro t ht i j adj
  exact (((z.bracket L i (prefix_bound hw i t)).2).trans_lt
    (pass t ht i j adj)).trans_le (z.bracket L j (prefix_bound hw j t)).1

theorem ordered_reverse (old : ∀ i, Vertex M (z.F i)) (L : ChainTuple p z.width) :
    z.ordered (PrimeFlags.reverseOrder (rankList z.width)) L := by
  have e := PrimeFlags.reverse_feasible (z.table old L)
  rw [table,test_criterion] at e
  exact e

end Persistence.Profile
