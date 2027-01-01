import Persistence.Chart
import Persistence.LineLists

/-! The reverse comparison under the full, affordable short-line criterion. -/
noncomputable section
namespace Persistence.FiniteIncidence
open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open Cubic ShortLines
open scoped TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {δ θ : ℝ} {p : ℕ} [Fact p.Prime]

theorem cheap_axis (h : Normalized M) (rank : (⊥ : Submodule ℝ E) < ⊤)
    (cut : finrank ℝ E * θ < Real.logb 2 p)
    {U : Submodule ℝ E} (hu : U ∈ shortLines M θ)
    {W : Submodule (ZMod p) (ZMod p ⊗[ℤ] M)} (inc : (inside M U).baseChange (ZMod p) ≤ W) :
    outgoing (preimageGrade W) ⊥ ≤ cost M U := by
  have b := h.nonneg hu.1
  have lim := (mul_le_mul_of_nonneg_left hu.2.2 (Nat.cast_nonneg (finrank ℝ E))).trans_lt cut
  refine (cheap_residual h Fact.out W rank b lim).mpr ⟨U,hu.1,?_,?_,inc⟩
  · exact bot_lt_iff_ne_bot.mpr fun eq => Nat.one_ne_zero (hu.2.1.symm.trans
      (Submodule.finrank_eq_zero.mpr eq))
  · simp [dim,hu.2.1]


abbrev ModBasis (M : Submodule ℤ E) (p : ℕ) [Fact p.Prime] :=
  Basis (Fin (finrank ℝ E)) (ZMod p) (ZMod p ⊗[ℤ] M)

def AlignedLines (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (θ : ℝ) (b : ModBasis M p) :=
  ∃ (f : shortLines M θ ↪ Fin (finrank ℝ E)) (g : shortLines (dual M) θ ↪ Fin (finrank ℝ E)),
    (∀ i, (inside M i.val).baseChange (ZMod p) = ZMod p ∙ b (f i)) ∧
    (∀ j, ((inside (dual M) j.val).baseChange (ZMod p)).map
      (perfectPair M p).toLinearMap = ZMod p ∙ b.dualBasis (g j))

theorem aligned_lines (h : Normalized M) (a : Allowance (finrank ℝ E) δ)
    (lt : δ < Real.logb 2 p) :
    ∃ b : ModBasis M p, ∀ θ ≤ δ, AlignedLines M θ b := by
  have sm : ∀ j, 2 ≤ j → j ≤ finrank ℝ E → δ < circuitConstant j :=
    fun j hj jr => threshold a.1 (a.2 (hj.trans jr)) j hj jr
  obtain ⟨b,f,g,hf,hg⟩ := line_coordinates h a.1 sm (a.prime_bound Fact.out lt)
  refine ⟨b,?_⟩
  intro θ le
  have sub (L : Submodule ℤ E) : shortLines L θ ⊆ shortLines L δ :=
    fun _ u => ⟨u.1,u.2.1,u.2.2.trans le⟩
  exact ⟨(Set.embeddingOfSubset _ _ (sub M)).trans f,
    (Set.embeddingOfSubset _ _ (sub (dual M))).trans g,fun i => hf ⟨_,sub M i.property⟩,
    fun j => hg ⟨_,sub (dual M) j.property⟩⟩


theorem axes_onto (n : (shortLines M θ).ncard = finrank ℝ E)
    (f : shortLines M θ ↪ Fin (finrank ℝ E)) : Function.Surjective f := by
  classical
  let : Fintype (shortLines M θ) := (finite_lines M θ).fintype
  have size : Fintype.card (shortLines M θ) = Fintype.card (Fin (finrank ℝ E)) := by
    rwa [Fintype.card_fin,Set.fintypeCard_eq_ncard]
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,size⟩).surjective

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem primal_axis_iff (b : ModBasis M p) (F : Flag (Fin p) (finrank ℝ E)) (k : ℕ)
    (i : Fin (finrank ℝ E)) :
    ZMod p ∙ b i ≤ residualSpace b.equivFun F k ↔ F.val k (axis i) := by
  rw [span_singleton_le_iff_mem,residual_mem]
  have eq : code b.equivFun (b i) = axis i := by
    funext j
    rw [code_apply,Basis.equivFun_apply,Basis.repr_self,Finsupp.single_apply]
    by_cases h : i = j
    · simp [axis,h]
    · simp [axis,h,Ne.symm h]
  rw [eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem dual_axis_iff (b : ModBasis M p) (F : Flag (Fin p) (finrank ℝ E)) (k : ℕ)
    (i : Fin (finrank ℝ E)) :
    ZMod p ∙ b.dualBasis i ≤ (residualSpace b.equivFun F k).dualAnnihilator ↔
      AdaptiveFlags.annihilator (F.val k) (axis i) := by
  rw [span_singleton_le_iff_mem,mem_dualAnnihilator]
  have orth (x) : dot (code b.equivFun x) (axis i) = 0 ↔ b.dualBasis i x = 0 := by
    rw [dot_axis,code_apply,map_eq_zero_iff _ (ZMod.finEquiv p).symm.injective,Basis.dualBasis_apply]
    rfl
  constructor
  · intro test x hx
    obtain ⟨x,rfl⟩ := (code b.equivFun).surjective x
    exact (orth x).mpr (test x hx)
  · intro test x hx
    exact (orth x).mp (test _ hx)


end Persistence.FiniteIncidence

noncomputable section
namespace Persistence.FiniteIncidence

open Module Submodule Adaptation LatticeFiltration AdaptiveFlags FlagRepresentatives
open scoped TensorProduct
variable {d p : ℕ} [Fact p.Prime] {r : Fin d → ℕ} {selected : Fin d → Prop} {g : Fin d → ℝ}
open Cubic
variable {E : Fin d → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {M : ∀ i, Submodule ℤ (E i)} [∀ i, DiscreteTopology (M i)] [∀ i, IsZLattice ℝ (M i)]

/-- Full lists on the two incident sides and affordability of every
cross pair. With nonempty finite lists this tests one maximum per side. -/
def Affordable (M : ∀ i, Submodule ℤ (E i)) (p : ℕ) (g : Fin d → ℝ)
    (selected : Fin d → Prop) :=
  ∀ i j : Fin d, selected i → j.val = i.val + 1 →
    let θ := Real.logb 2 p - g i
    (shortLines (dual (M i)) θ).ncard = ranks E i ∧
    (shortLines (M j) θ).ncard = ranks E j ∧
    ∀ U ∈ shortLines (dual (M i)) θ, ∀ V ∈ shortLines (M j) θ,
      cost (dual (M i)) U + cost (M j) V ≤ θ

abbrev Readout (M : ∀ i, Submodule ℤ (E i)) (p : ℕ) [Fact p.Prime] :=
  ∀ i, Coord p (ranks E i) (ZMod p ⊗[ℤ] M i)

def event (M : ∀ i, Submodule ℤ (E i)) (e : Readout M p) (g : Fin d → ℝ)
    (selected : Fin d → Prop) :=
  PrimeFlags.AmbientEvent (prime p) (r:=ranks E)
    (fun w L => survives M e g selected w.reverse (history (prime p) L))

abbrev cubes (E : Fin d → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] :=
  fun i => cube (E i)

abbrev axes (E : Fin d → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] :=
  fun i => cubeBasis (E i)


def coversCuts (M : ∀ i, Submodule ℤ (E i)) [∀ i, DiscreteTopology (M i)]
    [∀ i, IsZLattice ℝ (M i)] (g : Fin d → ℝ) (selected : Fin d → Prop)
    (b : ∀ i, ModBasis (M i) p) :=
  ∀ i j : Fin d, selected i → j.val = i.val + 1 →
    AlignedLines (M i) (Real.logb 2 p - g i) (b i) ∧
    AlignedLines (M j) (Real.logb 2 p - g i) (b j)

variable (h : ∀ i, Normalized (M i))
    (rank : ∀ i, (⊥ : Submodule ℝ (E i)) < ⊤)
    (q : Qualifies p (ranks E) selected g)
include h rank q

omit rank in
theorem aligned_grades : ∃ b : ∀ i, ModBasis (M i) p, coversCuts M g selected b := by
  obtain ⟨δ,ok,le⟩ := q.budgets
  choose b hb using fun i => aligned_lines (h i) (ok i).1 (ok i).2
  exact ⟨b,fun i j s adj => ⟨hb i _ (le i j s adj).1,hb j _ (le i j s adj).2⟩⟩

theorem affordable_failure {b : ∀ i, ModBasis (M i) p} (align : coversCuts M g selected b)
    (good : Affordable M p g selected) (F : Flags (Fin p) (ranks E))
    (i j : Fin d) (a t : ℕ) (s : selected i) (adj : j.val = i.val + 1)
    (fail : ¬separated (cubes E) (chart (axes E) p) g F i j a t) :
    ¬separated M (fun k => (b k).equivFun) g F i j a t := by
  obtain ⟨left,right⟩ := (cubic_failure rank q (axes E)
    (fun k => cube_orthonormal (E k)) F i j a t s adj).mp fail
  obtain ⟨x,hx⟩ := (coordinate_iff _).mp left
  obtain ⟨y,hy⟩ := (coordinate_iff _).mp right
  obtain ⟨⟨_,l,_,hl⟩,⟨r,_,hr,_⟩⟩ := align i j s adj
  obtain ⟨nl,nr,pair⟩ := good i j s adj
  obtain ⟨U,rfl⟩ := axes_onto nl l x
  obtain ⟨V,rfl⟩ := axes_onto nr r y
  let W := residualSpace (b i).equivFun (F i) a
  let Y := residualSpace (b j).equivFun (F j) t
  have lu : (inside (dual (M i)) U.val).baseChange (ZMod p) ≤ Persistence.annihilator W := by
    change _ ≤ W.dualAnnihilator.comap (perfectPair (M i) p).toLinearMap
    rw [← map_le_iff_le_comap,hl]
    exact (dual_axis_iff (b i) _ _ _).mpr hx
  have rv : (inside (M j) V.val).baseChange (ZMod p) ≤ Y := by
    rw [hr]
    exact (primal_axis_iff (b j) _ _ _).mpr hy
  obtain ⟨gap,u⟩ := q i j s adj
  have lt : Real.logb 2 p - g i < Real.logb 2 p := sub_lt_self _ gap
  have L := cheap_axis (normalized_dual (h i)) (rank i)
    ((u.smaller (le_max_left _ _)).prime_bound Fact.out lt) U.property lu
  have R := cheap_axis (h j) (rank j)
    ((u.smaller (le_max_right _ _)).prime_bound Fact.out lt) V.property rv
  change ¬ incoming (preimageGrade W) ⊤ < g i + outgoing (preimageGrade Y) ⊥
  linarith only [L,R,pair U.val U.property V.val V.property,dual_endpoint Fact.out (rank i) W]


/-- Under the manuscript's short-line condition, every cubic failure
can be forced in the aligned basis. Counts are chart-independent. -/
theorem affordable_equal (e : Readout M p) (good : Affordable M p g selected) :
    ∃ n, PrimeFlags.Count (event M e g selected) n ∧
      PrimeFlags.Count (event (cubes E) (chart (axes E) p) g selected) n := by
  obtain ⟨b,align⟩ := aligned_grades h q
  let f : Readout M p := fun i => (b i).equivFun
  have cmp : PrimeFlags.NoMore (event M f g selected)
      (event (cubes E) (chart (axes E) p) g selected) := by
    apply compare_history (survives M f g selected)
      (survives (cubes E) (chart (axes E) p) g selected) (Change.refl _)
    intro w X yes i j a t test ha ht
    by_contra fail
    exact affordable_failure h rank q align good (forget X) i j a t test.1 test.2.1 fail
      (yes i j a t test ha ht)
  obtain ⟨u,v,hu,hv,le⟩ := cmp
  obtain ⟨x,y,hx,hy,ge⟩ := cubic_minimum rank q h f
  obtain ⟨n,hn,hn'⟩ := chart_counts M e f g selected
  have eq : n = v := by
    have := hn'.unique hu
    have := hn'.unique hy
    have := hv.unique hx
    omega
  exact ⟨n,hn,eq.symm ▸ hv⟩

end Persistence.FiniteIncidence
