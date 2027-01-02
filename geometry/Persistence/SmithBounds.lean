import Persistence.SmithCost

/-! CCXXIX §3. Extremal Smith sums for arbitrary nested sections. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} {U V : Submodule ℝ E} {d : ℕ} {t : Fin d → ℝ}

/-- The order on the diagonal encodes divisibility. No lower bound by
one is imposed on the first factor. -/
structure Factors (t : Fin d → ℝ) : Prop where
  pos : ∀ i, 0 < t i
  divides : ∀ i j, i ≤ j → ∃ m : ℕ, t j = m * t i

theorem Factors.mono (h : Factors t) : Monotone t := by
  intro i j ij
  obtain ⟨m,e⟩ := h.divides i j ij
  have pos : 0 < (m:ℝ) := pos_of_mul_pos_left (e ▸ h.pos j) (h.pos i).le
  rw [e]
  exact le_mul_of_one_le_left (h.pos _).le (by exact_mod_cast (Nat.cast_pos.mp pos))

def z (t : Fin d → ℝ) (i : Fin d) := Real.logb 2 (t i)

theorem Factors.logs (h : Factors t) : Monotone (z t) :=
  fun i j ij => (Real.logb_le_logb (by norm_num) (h.pos i) (h.pos j)).mpr (h.mono ij)


theorem pivot (orbit : Over M N t) (h : Factors t) (i : Fin d) :
    ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      L ≤ N ∧ L ≤ dilate (t i) M ∧
      cost L ⊤ - cost (dilate (t i) M) ⊤ = ∑ j, (max (z t j) (z t i) - z t i) ∧
      cost L ⊤ - cost N ⊤ = ∑ j, (max (z t j) (z t i) - z t j) := by
  obtain ⟨b,hb,hn⟩ := orbit
  let s := fun j => max (t j) (t i)
  have ps : ∀ j, 0 < s j := fun j => (h.pos j).trans_le (le_max_left _ _)
  obtain ⟨disc,lat⟩ := full_lattice b ps
  have eq (j) : Real.logb 2 (s j) = max (z t j) (z t i) := by
    rcases le_total j i with a|a
    · exact congrArg (Real.logb 2) (max_eq_right (h.mono a)) |>.trans
        (max_eq_right (h.logs a)).symm
    exact congrArg (Real.logb 2) (max_eq_left (h.mono a)) |>.trans
        (max_eq_left (h.logs a)).symm
  have sc := total b (t:=fun _ => t i) (fun _ => h.pos i)
  rw [constant,hb] at sc
  refine ⟨lattice b s,disc,lat,?_,?_,?_,?_⟩
  · rw [← hn]
    apply lattice_le
    intro j
    rcases le_total j i with a|a
    · rw [show s j = t i from max_eq_right (h.mono a)]
      exact h.divides j i a
    exact ⟨1,by simpa only [Nat.cast_one,one_mul] using max_eq_left (h.mono a)⟩
  · rw [← hb,← constant]
    apply lattice_le
    intro j
    rcases le_total j i with a|a
    · exact ⟨1,by simpa only [Nat.cast_one,one_mul] using max_eq_right (h.mono a)⟩
    rw [show s j = t j from max_eq_left (h.mono a)]
    exact h.divides i j a
  · rw [total b ps,hb,sc,Finset.sum_sub_distrib]
    simp only [eq,z,add_sub_add_left_eq_sub]
  · rw [total b ps,← hn,total b h.pos,Finset.sum_sub_distrib]
    simp only [eq,z,add_sub_add_left_eq_sub]

/-- Extremal sums of k log factors. -/
def largest (t : Fin d → ℝ) (k : ℕ) := ∑ j : Fin d with d-k ≤ j.val, z t j
def smallest (t : Fin d → ℝ) (k : ℕ) := ∑ j : Fin d with j.val < k, z t j

theorem upper_pivot (h : Factors t) (i : Fin d) {k : ℕ} (size : d-i.val = k) :
    largest t k = k * z t i + ∑ j, (max (z t j) (z t i) - z t i) := by
  have E : univ.filter (fun j : Fin d => d-k ≤ j.val) = Ici i := by
    ext j; simp only [mem_filter,mem_univ,true_and,mem_Ici]; omega
  have eq : ∑ j, (max (z t j) (z t i) - z t i) =
      ∑ j ∈ Ici i, (z t j - z t i) := by
    rw [← sum_filter_of_ne (p:=fun j => i ≤ j) (by
      intro j _ nz
      exact le_of_not_gt fun lt => nz (sub_eq_zero.mpr (max_eq_right (h.logs lt.le)))),
      show univ.filter (fun j => i ≤ j) = Ici i by ext; simp]
    exact sum_congr rfl fun j hj => by rw [max_eq_left (h.logs (mem_Ici.mp hj))]
  rw [largest,E,eq,sum_sub_distrib,sum_const,Fin.card_Ici,size,nsmul_eq_mul]
  ring

theorem lower_pivot (h : Factors t) (i : Fin d) {k : ℕ} (size : i.val+1 = k) :
    smallest t k = k * z t i - ∑ j, (max (z t j) (z t i) - z t j) := by
  have E : univ.filter (fun j : Fin d => j.val < k) = Iic i := by
    ext j; simp only [mem_filter,mem_univ,true_and,mem_Iic]; omega
  have eq : ∑ j, (max (z t j) (z t i) - z t j) =
      ∑ j ∈ Iic i, (z t i - z t j) := by
    rw [← sum_filter_of_ne (p:=fun j => j ≤ i) (by
      intro j _ nz
      exact le_of_not_gt fun lt => nz (sub_eq_zero.mpr (max_eq_left (h.logs lt.le)))),
      show univ.filter (fun j => j ≤ i) = Iic i by ext; simp]
    exact sum_congr rfl fun j hj => by rw [max_eq_right (h.logs (mem_Iic.mp hj))]
  rw [smallest,E,eq,sum_sub_distrib,sum_const,Fin.card_Iic,size,nsmul_eq_mul]
  ring

variable [DiscreteTopology M] [IsZLattice ℝ M] [DiscreteTopology N] [IsZLattice ℝ N]

omit [FiniteDimensional ℝ E] [DiscreteTopology M] [IsZLattice ℝ M] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology N] [IsZLattice ℝ N] in
theorem Over.rank (orbit : Over M N t) : finrank ℝ E = d := by
  obtain ⟨b,_,_⟩ := orbit
  rw [finrank_eq_card_basis b,Fintype.card_fin]

theorem Over.full (orbit : Over M N t) (h : Factors t) (i : Fin d) :
    Full M U ↔ Full N U := by
  obtain ⟨L,disc,lat,left,right,_⟩ := pivot orbit h i
  have := dilate_lattice M (h.pos i)
  obtain ⟨_,a⟩ := between_of_le left
  obtain ⟨_,b⟩ := between_of_le right
  exact (full_dilate (h.pos i)).symm.trans (b.full.trans a.full.symm)

theorem translate (orbit : Over M N t) (h : Factors t)
    (hu : Full M U) (hv : Full M V) (uv : U ≤ V) (i : Fin d) :
    let change := cost N V - cost N U - (cost M V - cost M U)
    let step := (dim V - dim U) * z t i
    step - (∑ j, (max (z t j) (z t i) - z t j)) ≤ change ∧
    change ≤ step + ∑ j, (max (z t j) (z t i) - z t i) := by
  obtain ⟨L,disc,lat,left,right,e,f⟩ := pivot orbit h i
  have := dilate_lattice M (h.pos i)
  obtain ⟨lo,hi⟩ := nested left ((orbit.full h i).mp hu) ((orbit.full h i).mp hv) uv
  obtain ⟨l,u⟩ := nested right ((full_dilate (h.pos i)).mpr hu) ((full_dilate (h.pos i)).mpr hv) uv
  rw [f] at hi
  rw [e] at u
  rw [cost_dilate (h.pos i) hu,cost_dilate (h.pos i) hv] at l u
  dsimp only [z] at *
  constructor <;> linarith

/-- All sections of all rational subquotients, including those with
no coordinate description in the given Smith basis. -/
theorem subquotient (orbit : Over M N t) (h : Factors t)
    (hu : Full M U) (hv : Full M V) (uv : U < V) :
    let k := finrank ℝ V - finrank ℝ U
    let change := cost N V - cost N U - (cost M V - cost M U)
    smallest t k ≤ change ∧ change ≤ largest t k := by
  intro k change
  have lt := finrank_lt_finrank_of_lt uv
  have upper := V.finrank_le
  rw [orbit.rank] at upper
  have cast : (k : ℝ) = dim V - dim U := Nat.cast_sub lt.le
  let i : Fin d := ⟨k-1,by omega⟩
  let j : Fin d := ⟨d-k,by omega⟩
  rw [lower_pivot h i (by dsimp [i,k]; omega),upper_pivot h j (by dsimp [j,k]; omega),cast]
  exact ⟨(translate orbit h hu hv uv.le i).1,(translate orbit h hu hv uv.le j).2⟩

end Persistence.Smith
