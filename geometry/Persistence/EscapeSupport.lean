import Persistence.EscapeSmith

/-! No supplied Smith basis is required to restrict the search to a
single prime. The least feasible modulus divides every feasible modulus. -/
noncomputable section
namespace Persistence.Escape
open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {m : ℕ} {a c : ℚ}

/-- An optimal representative is primitive. Any other rational scale
putting the lattice inside M is an integral multiple of this one. -/
private theorem primitive [Nontrivial E] (ha : 0 < a) (hc : 0 < c)
    (d : Between M (dilate a N) (spread M N)) (le : dilate c N ≤ M) :
    ∃ k : ℕ, c = k * a := by
  let k := ⌊c/a⌋₊
  let r := c/a - k
  have low : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have small : r < 1 := by unfold r k; linarith [Nat.lt_floor_add_one (c/a)]
  by_cases zero : r = 0
  · exact ⟨k,(div_eq_iff ha.ne').mp (sub_eq_zero.mp zero)⟩
  have rp := low.lt_of_ne (Ne.symm zero)
  have rpos : 0 < (r:ℝ) := by exact_mod_cast rp
  have sub : dilate (r:ℝ) (dilate a N) ≤ M := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_dilate.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_dilate.mp hy
    have eq : r*a = c - k*a := by unfold r; rw [sub_mul,div_mul_cancel₀ _ ha.ne']
    rw [← mul_smul,← Rat.cast_mul,eq,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,sub_smul,
      mul_smul,Nat.cast_smul_eq_nsmul]
    exact M.sub_mem (le ⟨z,hz,rfl⟩) (M.toAddSubgroup.nsmul_mem (d.upper ⟨z,hz,rfl⟩) _)
  let b := finBasisOfFinrankEq ℤ _ (ZLattice.rank ℝ M)
  let B := b.ofZLatticeBasis ℝ M
  let i : Fin (finrank ℝ E) := ⟨0,finrank_pos⟩
  have e : span ℤ (Set.range B) = M := b.ofZLatticeBasis_span ℝ M
  have pos := d.pos
  have inc (x : E) (hx : x ∈ M) :
      ((r:ℝ) * spread M N) • x ∈ dilate (r:ℝ) (dilate a N) := by
    rw [mul_smul,Nat.cast_smul_eq_nsmul,smul_mem_dilate rpos]
    exact d.lower x hx
  obtain ⟨n,eq⟩ := coordinate B i (show 0 < (r:ℝ) * spread M N by positivity)
    (by rw [e]; exact sub (inc _ (e.le (subset_span (Set.mem_range_self i)))))
  have f : Fits M N n := by
    refine ⟨r*a,mul_pos rp ha,?_⟩
    rw [Rat.cast_mul,mul_dilate]
    refine ⟨Nat.cast_pos.mp (eq ▸ (show 0 < (r:ℝ)*spread M N by positivity)),?_,sub⟩
    intro x hx
    rw [← Nat.cast_smul_eq_nsmul ℝ,← eq]
    exact inc _ hx
  have lt : (n:ℝ) < spread M N := by
    rw [← eq]
    exact mul_lt_of_lt_one_left (by positivity) (by exact_mod_cast small)
  exact (not_lt_of_ge f.bound (Nat.cast_lt.mp lt)).elim

variable [DiscreteTopology N] [IsZLattice ℝ N] [Nontrivial E]

theorem divides (f : Fits M N m) : spread M N ∣ m := by
  have rel : Related M N := ⟨_,f⟩
  obtain ⟨a,ha,d⟩ := rel.attained
  obtain ⟨c,hc,g⟩ := f
  obtain ⟨i,u⟩ := primitive ha hc d g.upper
  have p := d.pos
  have pm := g.pos
  have rev := reverse ha d
  nth_rw 2 [spread_symm rel] at rev
  obtain ⟨j,v⟩ := primitive (by positivity : 0 < (spread M N:ℚ)/a)
    (by positivity : 0 < (m:ℚ)/c) rev (reverse hc g).upper
  refine ⟨i*j,?_⟩
  have eq : (m:ℚ) = spread M N * ((i:ℚ)*j) := by
    rw [div_eq_iff hc.ne',u] at v
    rw [v]
    field_simp
  exact_mod_cast eq

theorem single_support {p : ℕ} (hp : p.Prime) (rel : Related M N) :
    (∃ n : ℕ, spread M N = p^n) ↔ ∃ n : ℕ, Fits M N (p^n) := by
  constructor
  · rintro ⟨n,e⟩
    exact ⟨n,e ▸ rel.attained⟩
  rintro ⟨n,f⟩
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (divides f)
  exact ⟨k,eq⟩

omit [FiniteDimensional ℝ E] [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] [Nontrivial E] in
theorem nonneg (h : Related M N) : 0 ≤ distance M N :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast h.attained.pos)

section Classes
variable [MeasurableSpace E] [BorelSpace E] {V : Submodule ℝ E}

omit [Nontrivial E] in
/-- Formulation directly in terms of actual lattices with finite index
in both directions relative to their intersection. -/
theorem ordinary_classes (v : Vertex M V) (lo : ⊥ < V) (hi : V < ⊤) :
    IsLeast {x | ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      M.toAddSubgroup.IsFiniteRelIndex L.toAddSubgroup ∧
      L.toAddSubgroup.IsFiniteRelIndex M.toAddSubgroup ∧
      ¬ Vertex L V ∧ distance M L = x}
      (Real.logb 2 (⌈(2:ℝ) ^ gap M V⌉₊ : ℕ)) := by
  convert ordinary v lo hi using 1
  ext x
  simp only [losses,Set.mem_ofPred,commensurable,true_and,and_assoc]

omit [Nontrivial E] in
/-- At one prime the admissible classes are those with a representative
between the prime-power multiple and the original lattice. -/
theorem prime_classes (v : Vertex M V) (lo : ⊥ < V) (hi : V < ⊤) (p : ℕ) (hp : p.Prime) :
    IsLeast {x | ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      (∃ (n : ℕ) (q : ℚ), 0 < q ∧ Between M (dilate (q:ℝ) L) (p^n)) ∧
      ¬ Vertex L V ∧ distance M L = x}
      ((⌈gap M V / Real.logb 2 p⌉₊ : ℕ) * Real.logb 2 p) := by
  have pos := finrank_lt_finrank_of_lt (lo.trans_le le_top)
  rw [finrank_bot,finrank_top] at pos
  have := finrank_pos_iff.mp pos
  convert prime v lo hi p hp using 1
  ext x
  constructor
  · rintro ⟨L,disc,lat,⟨n,f⟩,lost,e⟩
    have rel : Related M L := ⟨p^n,f⟩
    exact ⟨L,disc,lat,rel,lost,(single_support hp rel).mpr ⟨n,f⟩,e⟩
  rintro ⟨L,disc,lat,rel,lost,s,e⟩
  exact ⟨L,disc,lat,(single_support hp rel).mp s,lost,e⟩

end Classes
end Persistence.Escape
