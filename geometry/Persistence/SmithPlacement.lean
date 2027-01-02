import Persistence.SmithOptimization
import Persistence.SmithSection
import Persistence.SmithPerm

/-! CCXXIX §3.2. One placement of the specified diagonal simultaneously
maximizes and minimizes the changes in the two neighboring quotients. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {U V W : Submodule ℝ E} {d : ℕ} {t : Fin d → ℝ}

set_option maxHeartbeats 600000 in
theorem placement_le (size : finrank ℝ E = d) (h : Factors t)
    (hu : Full M U) (hv : Full M V) (hw : Full M W) (uv : U ≤ V) (vw : V ≤ W) :
    ∃ N, Over M N t ∧ slope N U V = upperMean M t U V ∧
      slope N V W = lowerMean M t V W := by
  classical
  let S : Finset (Submodule ℝ E) := {U,V,W}
  have full : ∀ i : S, Full M i.val := by
    rintro ⟨i,hi⟩
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have chain : ∀ i j : S, i.val ≤ j.val ∨ j.val ≤ i.val := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    simp only [S,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      simp [uv,vw,uv.trans vw]
  obtain ⟨ι,c,finite,basis⟩ := flag_basis (fun i : S => i.val) full chain
  let := Fintype.ofFinite ι
  let b := c.ofZLatticeBasis ℝ M
  have hb : span ℤ (Set.range b) = M := c.ofZLatticeBasis_span ℝ M
  let F (X : Submodule ℝ E) := univ.filter (fun i => (c i : E) ∈ X)
  have coord (X) (hx : X ∈ S) : X = span ℝ (b '' (F X : Set ι)) := by
    simpa only [F,coe_filter,mem_univ,true_and] using (basis ⟨X,hx⟩).2
  have rank (X) (hx : X ∈ S) : finrank ℝ X = (F X).card :=
    (coordinate_volume b _ (coord X hx)).2.1
  have incl {X Y} (xy : X ≤ Y) : F X ⊆ F Y :=
    fun _ hi => mem_filter.mpr ⟨mem_univ _,xy (mem_filter.mp hi).2⟩
  have dis : Disjoint (F V \ F U) (F W \ F V) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1
  obtain ⟨e,largestBlock,smallestBlock⟩ :=
    perm ((finrank_eq_card_basis b).symm.trans size) _ _ dis
  let N := lattice b (fun i => t (e i))
  refine ⟨N,⟨b.reindex e,?_,?_⟩,?_⟩
  · rw [Basis.coe_reindex,Set.range_comp,e.symm.surjective.range_eq,Set.image_univ,hb]
  · have eq : (fun i => t i • b.reindex e i) = (fun i => t (e i) • b i) ∘ e.symm := by
      funext i
      simp
    rw [lattice,eq,Set.range_comp,e.symm.surjective.range_eq,Set.image_univ]
    rfl
  have diff (X Y) (hx : X ∈ S) (hy : Y ∈ S) (xy : X ≤ Y) :
      slope N X Y = slope M X Y + (∑ i ∈ F Y \ F X, z t (e i)) / (dim Y - dim X) := by
    have ch (T) (ht : T ∈ S) : cost N T = cost M T + ∑ i ∈ F T, z t (e i) := by
      have g := coordinate_cost b _ (t:=fun i => t (e i)) (fun i => h.pos _) (coord T ht)
      rw [hb] at g
      exact g
    rw [slope,ch X hx,ch Y hy,sum_sdiff_eq_sub (incl xy),slope]
    ring
  have a : U ∈ S := by simp [S]
  have m : V ∈ S := by simp [S]
  have w : W ∈ S := by simp [S]
  have left : ∑ i ∈ F V \ F U, z t (e i) = largest t (finrank ℝ V - finrank ℝ U) := by
    rw [rank _ a,rank _ m,← card_sdiff_of_subset (incl uv),largest]
    exact sum_equiv e (fun i => by simpa only [mem_filter,mem_univ,true_and] using largestBlock i)
      (fun i _ => rfl)
  have right : ∑ i ∈ F W \ F V, z t (e i) = smallest t (finrank ℝ W - finrank ℝ V) := by
    rw [rank _ m,rank _ w,← card_sdiff_of_subset (incl vw),smallest]
    exact sum_equiv e (fun i => by simpa only [mem_filter,mem_univ,true_and] using smallestBlock i)
      (fun i _ => rfl)
  rw [diff _ _ a m uv,diff _ _ m w vw,left,right]
  exact ⟨rfl,rfl⟩

theorem placement (size : finrank ℝ E = d) (h : Factors t)
    (hu : Full M U) (hv : Full M V) (hw : Full M W) (uv : U < V) (vw : V < W) :
    ∃ N, Over M N t ∧ slope N U V = upperMean M t U V ∧
      slope N V W = lowerMean M t V W :=
  placement_le size h hu hv hw uv.le vw.le

end Persistence.Smith
