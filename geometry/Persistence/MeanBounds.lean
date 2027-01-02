import Persistence.Mean

/-!
CCXXIX §6. Count all skew lifts of the reverse word, compare with the
mean relaxation and exclude simultaneous completion on the left before
the right starts. Common positive fibers make equality pointwise.
-/
noncomputable section
namespace Persistence
open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple Schedule rankList Count AmbientEvent reverseOrder internal
  multinomial flags)
open scoped Classical

namespace Packing
variable {d p : ℕ} {r : Fin d → ℕ} [Fact p.Prime]

def scheduleMass (p : ℕ) (ns : List ℕ) (Q : List ℕ → Prop) : ℕ :=
  ∑ w ∈ schedules ns with Q w, p ^ increasingPairs w.reverse

def scheduleProbability (p : ℕ) (ns : List ℕ) (Q : List ℕ → Prop) : ℚ :=
  (scheduleMass p ns Q : ℚ) / multinomial p ns

theorem reverse_probability (p : ℕ) (ns : List ℕ) :
    scheduleProbability p ns (fun w => w = reverseOrder ns) = 1 / (multinomial p ns : ℚ) := by
  simp [scheduleProbability,scheduleMass,Finset.sum_filter,PrimeFlags.reverse_valid,
    ← pairs_reverse,PrimeFlags.reverse_pairs]

theorem constant_probability (Q : List ℕ → Prop) :
    (wordTotal (prime p) (r:=r) (fun w _ => Q w) : ℚ) / flags p (rankList r).sum =
      scheduleProbability p (rankList r) Q := by
  have pos : 0 < internal p (rankList r) := by
    have h := PrimeFlags.flags_positive (prime p) (rankList r).sum
    rw [← PrimeFlags.multinomial_normalization (prime p)] at h
    exact Nat.pos_of_mul_pos_right h
  simp only [wordTotal,Finset.sum_const,smul_eq_mul,tuple_card,pairs_reverse,
    ← PrimeFlags.multinomial_normalization (prime p),Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast pos.ne')

/-- For nested tests on the same history, equal probabilities force
agreement on every scheduled word and every tuple of internal chains. -/
theorem compare_words (P Q : List ℕ → ChainTuple p r → Prop)
    (sub : ∀ w, Schedule (rankList r) w → ∀ L, P w L → Q w L) :
    (wordTotal (prime p) P : ℚ) / flags p (rankList r).sum ≤
      (wordTotal (prime p) Q : ℚ) / flags p (rankList r).sum ∧
    ((wordTotal (prime p) P : ℚ) / flags p (rankList r).sum =
      (wordTotal (prime p) Q : ℚ) / flags p (rankList r).sum ↔
      ∀ w, Schedule (rankList r) w → ∀ L, Q w L → P w L) := by
  have a := count_words (prime p) P
  have b := count_words (prime p) Q
  have inc : ∀ x, AmbientEvent (prime p) P x → AmbientEvent (prime p) Q x := by
    rintro x ⟨w,hw,L,pass,atW⟩
    exact ⟨w,hw,L,sub w hw L pass,atW⟩
  have pos : 0 < (flags p (rankList r).sum : ℚ) :=
    by exact_mod_cast PrimeFlags.flags_positive (prime p) _
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast a.subset_le b inc) pos.le,?_⟩
  rw [div_left_inj' pos.ne',Nat.cast_inj]
  constructor
  · intro eq w hw L pass
    by_contra fail
    have fiber := (PrimeFlags.joint_law (prime p) (PrimeFlags.point (prime p) L) hw).card
    rw [PrimeFlags.point_count,one_mul] at fiber
    have disj : ∀ x, AmbientEvent (prime p) P x →
        PrimeFlags.joint w (PrimeFlags.point (prime p) L) x → False := by
      rintro x ⟨v,hv,K,hk,hit⟩ hx
      obtain ⟨rfl,rfl⟩ := PrimeFlags.point_unique (prime p) hw hv hx hit
      exact fail hk
    have lt := (a.disjoint fiber disj).subset_le b (by
      rintro x (h|h)
      · exact inc x h
      · exact ⟨w,hw,L,pass,h⟩)
    have : 0 < p ^ PrimeFlags.pairs w := pow_pos (Fact.out : p.Prime).pos _
    omega
  · intro rev
    apply Count.unique a
    apply b.congr
    intro x
    refine ⟨?_,inc x⟩
    rintro ⟨w,hw,L,pass,atW⟩
    exact ⟨w,hw,L,rev w hw L pass,atW⟩

end Packing

namespace Profile
open Split (Walk multiple)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {d p : ℕ} (z : Profile M d) [Fact p.Prime]

/-- At each vulnerable boundary exclude the state where every left
deletion has occurred and no right deletion has occurred. -/
def avoids (p : ℕ) (w : List ℕ) : Prop :=
  ∀ t ≤ w.length, ∀ i j : Fin d, j.val = i.val + 1 → vulnerable p z.gap i →
    (w.reverse.take t).count i.val = z.width i → (w.reverse.take t).count j.val ≠ 0

omit [Fact p.Prime] in
theorem mean_avoids {w} (pass : z.meanPass p w) : z.avoids p w := by
  intro t ht i j adj vul full zero
  have h := pass t ht i j adj
  have pos : (z.width i : ℝ) ≠ 0 := by exact_mod_cast (z.width_pos i).ne'
  rw [full,zero,meanAt,meanAt,div_self pos,one_mul,Nat.cast_zero,zero_div,zero_mul,add_zero] at h
  rw [vulnerable,z.gap_at i j adj] at vul
  linarith

theorem mean_probability (h : z.Exact) (p : ℕ) [Fact p.Prime] :
    ∃ a f : ℕ, Count (Walk M p (multiple p M)) f ∧ 0 < f ∧ Count (survivors M p) a ∧
      1 / (multinomial p (rankList z.width) : ℚ) ≤ (a : ℚ) / f ∧
      (a : ℚ) / f ≤ scheduleProbability p (rankList z.width) (z.meanPass p) ∧
      scheduleProbability p (rankList z.width) (z.meanPass p) ≤
        scheduleProbability p (rankList z.width) (z.avoids p) ∧
      (1 / (multinomial p (rankList z.width) : ℚ) = (a : ℚ) / f ↔
        ∀ w, Schedule (rankList z.width) w → ∀ L : ChainTuple p z.width,
          z.ordered w L → w = reverseOrder (rankList z.width)) ∧
      ((a : ℚ) / f = scheduleProbability p (rankList z.width) (z.meanPass p) ↔
        ∀ w, Schedule (rankList z.width) w → ∀ L : ChainTuple p z.width,
          z.meanPass p w → z.ordered w L) ∧
      ((a : ℚ) / f = scheduleProbability p (rankList z.width) (z.avoids p) ↔
        ∀ w, Schedule (rankList z.width) w → ∀ L : ChainTuple p z.width,
          z.avoids p w → z.ordered w L) := by
  have old := z.vertex h
  have ok := (z.ordered_count old p _).mpr (count_words (prime p) z.ordered)
  rw [← z.all_vertices h p] at ok
  have lo := compare_words (p:=p) (fun w _ => w = reverseOrder (rankList z.width))
    z.ordered (by rintro w _ L rfl; exact z.ordered_reverse old L)
  have hi := compare_words z.ordered (fun w _ => z.meanPass p w)
    (fun _ hw L => z.ordered_mean hw L)
  have ex := compare_words (p:=p) (r:=z.width) (fun w _ => z.meanPass p w)
    (fun w _ => z.avoids p w) (fun _ _ _ => z.mean_avoids)
  have other := compare_words z.ordered (fun w _ => z.avoids p w)
    (fun _ hw L pass => z.mean_avoids (z.ordered_mean hw L pass))
  rw [constant_probability,reverse_probability] at lo
  rw [constant_probability] at hi other
  rw [constant_probability,constant_probability] at ex
  exact ⟨_,_,z.total p,PrimeFlags.flags_positive (prime p) _,ok,lo.1,hi.1,ex.1,lo.2,hi.2,other.2⟩

end Profile
end Persistence
