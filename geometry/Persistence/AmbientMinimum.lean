import Persistence.AmbientTests
import Persistence.OrthogonalSum

/-! CCXXX §6. The comparison and both directions of equality on the
original Euclidean walks. The competitor has the same vertices and slopes. -/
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

/-- Orthogonal sum of cubic lattices with exactly the original block means. -/
def competitor := OrthogonalSum.cubic z.F z.mean

instance competitor_discrete : DiscreteTopology z.competitor :=
  OrthogonalSum.cubic_discrete z.F z.mono z.first z.last z.mean

instance competitor_lattice : IsZLattice ℝ z.competitor :=
  OrthogonalSum.cubic_lattice z.F z.mono z.first z.last z.mean

theorem competitor_vertices (h : z.Exact) :
    ∀ U, Vertex z.competitor U ↔ ∃ k, z.F k = U :=
  OrthogonalSum.cubic_canonical z.F z.mono z.first z.last z.mean (z.increasing h)

def reference (h : z.Exact) : Profile z.competitor d :=
  ⟨z.F,z.mono,z.first,z.last,fun k =>
    ((z.competitor_vertices h _).mpr ⟨k,rfl⟩).choose_spec.choose_spec.2.1.1⟩

theorem reference_exact (h : z.Exact) : (z.reference h).Exact := z.competitor_vertices h

theorem reference_mean (h : z.Exact) : (z.reference h).mean = z.mean :=
  funext (OrthogonalSum.cubic_mean z.F z.mono z.first z.last z.mean)

theorem reference_gap (h : z.Exact) : (z.reference h).gap = z.gap := by
  funext i
  unfold gap
  rw [z.reference_mean h]

abbrev spaces (i : Fin d) : Type := z.piece i

theorem reference_shape (h : z.Exact) : (z.reference h).normalized = cubes z.spaces :=
  funext (OrthogonalSum.cubic_shape z.F z.mono z.mean)

/-- Arbitrary coordinates on the actual normalized shapes give the same count. -/
theorem count_shapes (p : ℕ) [Fact p.Prime] (selected : Fin d → Prop)
    (C : ∀ i, Submodule ℤ (z.piece i)) (eq : z.normalized = C)
    (B : ∀ i, Basis (Fin (z.width i)) ℤ (C i)) (n : ℕ) :
    Count (z.tested p selected) n ↔ Count (event C (chart B p) z.gap selected) n := by
  subst C
  exact z.count_tested B p selected n

variable [Fact p.Prime] {sel : Fin d → Prop}

theorem count_reference (h : z.Exact) (p : ℕ) [Fact p.Prime] (selected : Fin d → Prop) (n : ℕ) :
    Count ((z.reference h).tested p selected) n ↔
      Count (event (cubes z.spaces) (chart (axes z.spaces) p) z.gap selected) n := by
  rw [(z.reference h).count_shapes p selected _ (z.reference_shape h) (axes z.spaces) n,
    z.reference_gap h]
  rfl

/-- CCXXX 6.1 for any selection of qualifying local tests on actual walks.
No restriction is imposed at ignored cuts. -/
theorem local_minimum (h : z.Exact) (q : Qualifies p z.width sel z.gap) :
    PrimeFlags.NoMore ((z.reference h).tested p sel) (z.tested p sel) ∧
      ((∃ n, Count (z.tested p sel) n ∧ Count ((z.reference h).tested p sel) n) ↔
        Maxima z.normalized p z.gap sel) := by
  constructor
  · obtain ⟨a,b,ha,hb,le⟩ :=
      cubic_minimum z.positive q (z.semistable h) (chart z.basis p)
    exact ⟨a,b,(z.count_reference h p sel a).mpr ha,(z.count_tested z.basis p sel b).mpr hb,le⟩
  · rw [← equality_maxima (z.semistable h) z.positive q (chart z.basis p)]
    exact exists_congr fun n => and_congr (z.count_tested z.basis p sel n)
      (z.count_reference h p sel n)

theorem vulnerable_iff (h : z.Exact) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Count (survivors M p) n ↔ Count (z.tested p (vulnerable p z.gap)) n :=
  (z.count_vulnerable h z.basis p n).trans
    (z.count_tested z.basis p _ n).symm

/-- All canonical spans must persist at every time. The comparison and
the characterization of equality both use the genuine index-p walks. -/
theorem ambient_minimum (h : z.Exact) (cut : Cutoff p z.width z.gap) :
    PrimeFlags.NoMore (survivors z.competitor p) (survivors M p) ∧
      ((∃ n, Count (survivors M p) n ∧ Count (survivors z.competitor p) n) ↔
        Maxima z.normalized p z.gap (vulnerable p z.gap)) := by
  obtain ⟨⟨a,b,ha,hb,le⟩,eq⟩ := z.local_minimum h (z.qualifies h cut)
  have e := (z.reference h).vulnerable_iff (z.reference_exact h) p
  rw [z.reference_gap h] at e
  refine ⟨⟨a,b,(e a).mpr ha,(z.vulnerable_iff h p b).mpr hb,le⟩,?_⟩
  exact (exists_congr fun n => and_congr (z.vulnerable_iff h p n) (e n)).trans eq

/-- Rational probabilities with the same positive flag count as denominator. -/
theorem ambient_probability (h : z.Exact) (cut : Cutoff p z.width z.gap) :
    ∃ a b f : ℕ, Count (Walk z.competitor p (multiple p z.competitor)) f ∧
      Count (Walk M p (multiple p M)) f ∧ 0 < f ∧
      Count (survivors z.competitor p) a ∧ Count (survivors M p) b ∧
      (a : ℚ) / f ≤ (b : ℚ) / f ∧
      ((a : ℚ) / f = (b : ℚ) / f ↔ Maxima z.normalized p z.gap (vulnerable p z.gap)) := by
  obtain ⟨⟨a,b,ha,hb,le⟩,eq⟩ := z.ambient_minimum h cut
  have pos := PrimeFlags.flags_positive (prime p) (finrank ℝ E)
  refine ⟨a,b,_,total_walks z.competitor p,total_walks M p,pos,ha,hb,
    div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity),?_⟩
  rw [div_left_inj' (by exact_mod_cast pos.ne'), Nat.cast_inj, ← eq]
  constructor
  · intro e
    exact ⟨a,e.symm ▸ hb,ha⟩
  · rintro ⟨n,hb',ha'⟩
    exact (ha.unique ha').trans (hb'.unique hb)

end Persistence.Profile
