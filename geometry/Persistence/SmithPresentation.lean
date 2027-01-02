import Persistence.SmithExchange
import Persistence.SmithInitial
import Persistence.SmithSection

/-! CCXXIX §§3–4. A commensurable pair has a positive rational Smith
diagonal. Its prefix log sums are intrinsic minima over rational sections,
so even the choice of diagonal is immaterial. -/
noncomputable section
namespace Persistence.Smith
open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M N : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology N] [IsZLattice ℝ N] {d : ℕ} {t u : Fin d → ℝ}

theorem presentation (size : finrank ℝ E = d) (rel : Escape.Related M N) :
    ∃ t : Fin d → ℝ, Over M N t ∧ Factors t ∧ ∀ i, ∃ q : ℚ, 0 < q ∧ t i = q := by
  obtain ⟨_,q,hq,d⟩ := rel
  have pq : 0 < (q:ℝ) := by exact_mod_cast hq
  have := dilate_lattice N pq
  obtain ⟨v,p,o,dvd⟩ := sorted (initial size d.upper)
  refine ⟨_,o.unscale hq,⟨fun i => div_pos (Nat.cast_pos.mpr (p i)) pq,?_⟩,?_⟩
  · intro i j ij
    obtain ⟨k,e⟩ := dvd i j ij
    exact ⟨k,by rw [e,Nat.cast_mul,mul_comm (v i : ℝ),mul_div_assoc]⟩
  intro i
  exact ⟨v i / q,div_pos (Nat.cast_pos.mpr (p i)) hq,by rw [Rat.cast_div,Rat.cast_natCast]⟩

theorem least_change (o : Over M N t) (h : Factors t) (k : ℕ) (le : k ≤ d) :
    IsLeast {x | ∃ U, Full M U ∧ finrank ℝ U = k ∧ cost N U - cost M U = x}
      (smallest t k) := by
  constructor
  · obtain ⟨b,hb,hn⟩ := o
    let s := univ.filter (fun i : Fin d => i.val < k)
    have card : s.card = k := by
      rcases le.eq_or_lt with rfl|lt
      · simp [s]
      have eq : s = Iio (⟨k,lt⟩ : Fin d) := by ext; simp [s,Fin.lt_def]
      rw [eq,Fin.card_Iio]
    let U := span ℝ (b '' (s : Set (Fin d)))
    obtain ⟨f,r,_⟩ := coordinate_volume b s (U:=U) rfl
    have e := coordinate_cost b s (U:=U) h.pos rfl
    rw [hb] at f e
    rw [hn] at e
    exact ⟨U,f,r.trans card,by rw [e,add_sub_cancel_left]; rfl⟩
  rintro _ ⟨U,hu,rfl,rfl⟩
  rcases (bot_le : ⊥ ≤ U).eq_or_lt with e|lo
  · subst U
    simp [smallest,cost_bot]
  have low := (subquotient o h full_bot hu lo).1
  simpa only [finrank_bot,Nat.sub_zero,cost_bot,sub_zero] using low

theorem unique (o : Over M N t) (h : Factors t) (o' : Over M N u) (h' : Factors u) :
    t = u := by
  have e (k) (le : k ≤ d) : smallest t k = smallest u k :=
    (least_change o h k le).unique (least_change o' h' k le)
  funext i
  have diff (x : Fin d → ℝ) :
      smallest x (i.val+1) = z x i + smallest x i.val := by
    have eq : univ.filter (fun j : Fin d => j.val < i.val+1) =
        insert i (univ.filter (fun j : Fin d => j.val < i.val)) := by ext; simp; omega
    rw [smallest,eq,sum_insert (by simp),smallest]
  have a := e (i.val+1) i.isLt
  rw [diff,diff,e _ i.isLt.le,add_left_inj] at a
  exact (Real.strictMonoOn_logb (by norm_num : (1:ℝ) < 2)).injOn (h.pos i) (h'.pos i) a

end Persistence.Smith
