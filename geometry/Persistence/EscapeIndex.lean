import Persistence.Escape

/-! The containment definition of commensurability agrees with finite
index of the intersection in each lattice. -/
noncomputable section
namespace Persistence.Escape
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : Submodule ℤ E}

private theorem clears (h : Related M N) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ N, n • x ∈ M := by
  obtain ⟨_,q,hq,d⟩ := h
  have pos := Rat.num_pos.mpr hq
  have den : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have eq : (q.num.toNat : ℝ) = (q.den : ℝ) * q := by
    rw [Rat.cast_def,mul_div_cancel₀ _ den]
    exact_mod_cast Int.toNat_of_nonneg pos.le
  refine ⟨q.num.toNat,by omega,fun x hx => ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,eq,mul_smul,Nat.cast_smul_eq_nsmul]
  exact M.toAddSubgroup.nsmul_mem (d.upper ⟨x,hx,rfl⟩) _

omit [InnerProductSpace ℝ E] in
private theorem index_annihilates (h : M.toAddSubgroup.IsFiniteRelIndex N.toAddSubgroup) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ N, n • x ∈ M := by
  let G := M.toAddSubgroup.addSubgroupOf N.toAddSubgroup
  have pos : 0 < G.index := Nat.pos_of_ne_zero
    (AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp h)
  exact ⟨G.index,pos,fun x hx => G.nsmul_index_mem ⟨x,hx⟩⟩

theorem of_indices (mn : M.toAddSubgroup.IsFiniteRelIndex N.toAddSubgroup)
    (nm : N.toAddSubgroup.IsFiniteRelIndex M.toAddSubgroup) : Related M N := by
  obtain ⟨m,hm,f⟩ := index_annihilates mn
  obtain ⟨n,hn,g⟩ := index_annihilates nm
  refine ⟨m*n,m,by positivity,mul_pos hm hn,?_,?_⟩
  · intro x hx
    rw [mem_dilate,Rat.cast_natCast,mul_smul]
    exact ⟨n • x,g _ hx,Nat.cast_smul_eq_nsmul ℝ _ _⟩
  rw [Rat.cast_natCast]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_dilate.mp hy
  rw [Nat.cast_smul_eq_nsmul]
  exact f x hx

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem index_finite [DiscreteTopology N] [IsZLattice ℝ N] (f : Related M N) :
    M.toAddSubgroup.IsFiniteRelIndex N.toAddSubgroup := by
  obtain ⟨n,hn,sub⟩ := clears f
  let L := dilate (n:ℝ) N
  have := dilate_lattice N (Nat.cast_pos.mpr hn)
  have incl (K : Submodule ℤ E) (g : ∀ x ∈ N, n • x ∈ K) : L ≤ K := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_dilate.mp h
    rw [Nat.cast_smul_eq_nsmul]
    exact g y hy
  have pos : 0 < (L.toAddSubgroup.relIndex N.toAddSubgroup : ℝ) := by
    have le := incl N (fun _ hx => N.toAddSubgroup.nsmul_mem hx _)
    rw [← ZLattice.covolume_div_covolume_eq_relIndex' _ _ le]
    exact div_pos (ZLattice.covolume_pos _ _) (ZLattice.covolume_pos _ _)
  have nz : 0 < L.toAddSubgroup.relIndex N.toAddSubgroup := by exact_mod_cast pos
  exact AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
    (ne_zero_of_dvd_ne_zero nz.ne' (AddSubgroup.relIndex_dvd_of_le_left _ (incl M sub)))

theorem commensurable [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] :
    Related M N ↔ M.toAddSubgroup.IsFiniteRelIndex N.toAddSubgroup ∧
      N.toAddSubgroup.IsFiniteRelIndex M.toAddSubgroup :=
  ⟨fun f => ⟨index_finite f,index_finite f.symm⟩,fun h => of_indices h.1 h.2⟩

end Persistence.Escape
