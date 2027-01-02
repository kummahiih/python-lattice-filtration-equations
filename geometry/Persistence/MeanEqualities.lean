import Persistence.MeanBounds
import Persistence.Through

/-!
CCXXIX §6. The three equality tests reduce to comparisons at one
boundary at a time, over the complete product of internal flags.
-/
noncomputable section
namespace Persistence.Profile

open Module Submodule Packing FiniteIncidence LatticeFiltration FlagRepresentatives
open PrimeFlags (ChainTuple Schedule rankList Count reverseOrder multinomial)
open Split (Walk multiple)

variable {d : ℕ} {r : Fin d → ℕ}

private abbrev Test (d : ℕ) := Fin d → Fin d → ℕ → ℕ → Prop

private def checkWord (T : Test d) (w : List ℕ) : Prop :=
  ∀ t ≤ w.length, ∀ i j : Fin d, j.val = i.val + 1 →
    T i j ((w.reverse.take t).count i.val) ((w.reverse.take t).count j.val)

private structure Regular (r : Fin d → ℕ) (T : Test d) : Prop where
  start : ∀ i j : Fin d, j.val = i.val + 1 → T i j 0 0
  stop : ∀ i j : Fin d, j.val = i.val + 1 → T i j (r i) (r j)
  easier : ∀ i j a b x y, x ≤ a → a ≤ r i → b ≤ y → y ≤ r j → T i j a b → T i j x y

private theorem local_iff {A : Test d} (reg : Regular r A) (B : Test d) :
    (∀ w, Schedule (rankList r) w → checkWord A w → checkWord B w) ↔
      ∀ i j : Fin d, j.val = i.val + 1 → ∀ a ≤ r i, ∀ b ≤ r j, A i j a b → B i j a b := by
  constructor
  · intro test i j adj a ha b hb hit
    obtain ⟨w,hw,⟨t,ht,atI,atJ⟩,reach⟩ := through_pair i j adj ha hb
    have ok : checkWord A w := by
      intro s _ u v uv
      rcases reach s u v uv with z|e|⟨rfl,rfl,lo,hi⟩
      · rw [z]
        exact reg.easier _ _ _ _ _ _ le_rfl (Nat.zero_le _) (Nat.zero_le _)
          (prefix_bound hw _ _) (reg.start u v uv)
      · rw [e]
        exact reg.easier _ _ _ _ _ _ (prefix_bound hw _ _) le_rfl le_rfl le_rfl
          (reg.stop u v uv)
      exact reg.easier _ _ _ _ _ _ lo ha hi (prefix_bound hw _ _) hit
    simpa only [atI,atJ] using test w hw ok t ht i j adj
  · intro test w hw pass t ht i j adj
    exact test i j adj _ (prefix_bound hw i t) _ (prefix_bound hw j t) (pass t ht i j adj)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
    {p : ℕ} (z : Profile M d) [Fact p.Prime]

private def strictTest (L : ChainTuple p z.width) : Test d :=
  fun i j a b => z.alpha L i a < z.beta L j b

private def meanTest (p : ℕ) : Test d :=
  fun i j a b => z.meanAt p i a < z.meanAt p j b

private def avoidTest (p : ℕ) : Test d :=
  fun i _ a b => vulnerable p z.gap i → a = z.width i → b ≠ 0

private theorem strict_regular (h : z.Exact) (L : ChainTuple p z.width) :
    Regular z.width (z.strictTest L) where
  start := z.initial L (z.vertex h)
  stop i j adj := by
    rw [strictTest,z.alpha_final,z.beta_final]
    exact add_lt_add_left (z.initial L (z.vertex h) i j adj) _
  easier i j a b x y xa ai by' yj hit :=
    ((z.alpha_mono L i x a xa ai).trans_lt hit).trans_le (z.beta_mono L j b y by' yj)

private theorem mean_regular (h : z.Exact) : Regular z.width (z.meanTest p) where
  start i j adj := by
    simpa only [meanTest,meanAt,Nat.cast_zero,zero_div,zero_mul,add_zero]
      using z.increasing h (show i < j by omega)
  stop i j adj := by
    have pos (u : Fin d) : (z.width u : ℝ) ≠ 0 := by exact_mod_cast (z.width_pos u).ne'
    rw [meanTest,meanAt,meanAt,div_self (pos _),div_self (pos _)]
    exact add_lt_add_left (z.increasing h (show i < j by omega)) _
  easier i j a b x y xa _ by' _ hit := by
    have mono (i : Fin d) : Monotone (z.meanAt p i) := by
      intro s t st
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast st) (Nat.cast_nonneg _))
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).one_le))) _
    exact ((mono i xa).trans_lt hit).trans_le (mono j by')

omit [Fact p.Prime] in
private theorem avoid_regular : Regular z.width (z.avoidTest p) where
  start i _ _ _ h := ((z.width_pos i).ne h).elim
  stop _ j _ _ _ := (z.width_pos j).ne'
  easier i j a b x y xa ai by' _ hit vul eq := by
    have := hit vul (by omega)
    omega

/-- On a full profile, initial endpoints are the respective block means. -/
theorem ends_zero (h : z.Exact) (L : ChainTuple p z.width) (i : Fin d) :
    z.alpha L i 0 = z.mean i ∧ z.beta L i 0 = z.mean i := by
  have e := (indexed_semistable z.F z.mono z.first z.last z.full h i).endpoints
    (z.full _) (z.full _) (z.step i)
  rw [first_onBlock (z.full _) (z.full _) (z.step i),
    last_onBlock (z.full _) (z.full _) (z.step i)] at e
  rw [alpha,beta,z.localGrade_zero]
  exact e.symm

/-- A successful word different from the reverse word exists exactly
when the first left drop can precede the last right drop somewhere. -/
theorem reverse_local (h : z.Exact) (L : ChainTuple p z.width) :
    (∀ w, Schedule (rankList z.width) w → z.ordered w L →
      w = reverseOrder (rankList z.width)) ↔
    ∀ i j : Fin d, j.val = i.val + 1 → z.beta L j (z.width j - 1) ≤ z.alpha L i 1 := by
  let clean : Test d := fun _ j a b => a = 0 ∨ b = z.width j
  have cmp := local_iff (z.strict_regular h L) clean
  constructor
  · intro test i j adj
    have le := cmp.mp (by
      intro w hw ok t _ u v uv
      rw [test w hw ok]
      exact reverse_clean _ t u v (by omega))
    apply le_of_not_gt
    intro hit
    have := le i j adj 1 (z.width_pos i) (z.width j - 1) (Nat.sub_le _ _) hit
    unfold clean at this
    have := z.width_pos j
    omega
  · intro all w hw ok
    apply reverse_only hw z.width_pos
    refine cmp.mpr ?_ w hw ok
    intro i j adj a ha b hb hit
    unfold clean
    by_contra! fail
    have lo := z.alpha_mono L i 1 a (by omega) ha
    have hi := z.beta_mono L j b (z.width j-1) (by omega) (Nat.sub_le _ _)
    exact (not_lt_of_ge (all i j adj)) ((lo.trans_lt hit).trans_le hi)

/-- Every isolated mean-passing pair is a necessary test, with no
further feasibility condition on the other grades. -/
theorem mean_local (h : z.Exact) (L : ChainTuple p z.width) :
    (∀ w, Schedule (rankList z.width) w → z.meanPass p w → z.ordered w L) ↔
    ∀ i j : Fin d, j.val = i.val + 1 → ∀ a ≤ z.width i, ∀ b ≤ z.width j,
      z.meanAt p i a < z.meanAt p j b → z.alpha L i a < z.beta L j b :=
  local_iff (z.mean_regular h) (z.strictTest L)

/-- At a vulnerable cut the two corner tests suffice. A nonvulnerable
cut has strict separation even for all left and no right deletions. -/
theorem avoids_local (h : z.Exact) (L : ChainTuple p z.width) :
    (∀ w, Schedule (rankList z.width) w → z.avoids p w → z.ordered w L) ↔
    ∀ i j : Fin d, j.val = i.val + 1 → vulnerable p z.gap i →
      z.alpha L i (z.width i-1) < z.mean j ∧
        z.mean i + Real.logb 2 p < z.beta L j 1 := by
  have cmp := local_iff (z.avoid_regular (p:=p)) (z.strictTest L)
  rw [show (∀ w, Schedule (rankList z.width) w → z.avoids p w → z.ordered w L) ↔ _ from cmp]
  constructor
  · intro all i j adj _
    have lo := all i j adj (z.width i-1) (Nat.sub_le _ _) 0 (Nat.zero_le _)
      (by intro _ eq; have := z.width_pos i; omega)
    have hi := all i j adj (z.width i) le_rfl 1 (z.width_pos j) (fun _ _ => one_ne_zero)
    rw [strictTest,(z.ends_zero h L j).2] at lo
    rw [strictTest,z.alpha_final,(z.ends_zero h L i).1] at hi
    exact ⟨lo,hi⟩
  intro all i j adj a ha b hb ok
  have lo : z.alpha L i (z.width i) = z.mean i + Real.logb 2 p := by
    rw [z.alpha_final,(z.ends_zero h L i).1]
  have hi := (z.ends_zero h L j).2
  by_cases vul : vulnerable p z.gap i
  · obtain ⟨left,right⟩ := all i j adj vul
    by_cases e : a = z.width i
    · have nb := ok vul e
      exact ((e ▸ lo : z.alpha L i a = _).trans_lt right).trans_le
        (z.beta_mono L j 1 b (by omega) hb)
    exact (((z.alpha_mono L i a _ (by omega : a ≤ z.width i-1) (Nat.sub_le _ _)).trans_lt
      left).trans_eq hi.symm).trans_le (z.beta_mono L j 0 b (Nat.zero_le _) hb)
  rw [vulnerable,z.gap_at i j adj] at vul
  exact ((z.alpha_mono L i a _ ha le_rfl).trans_lt
    (by rw [lo,hi]; linarith : z.alpha L i (z.width i) < z.beta L j 0)).trans_le
      (z.beta_mono L j 0 b (Nat.zero_le _) hb)

omit [Fact p.Prime] in
/-- Two independently chosen endpoint values can occur together. -/
theorem combine_endpoints (L K : ChainTuple p z.width) (i j : Fin d)
    (adj : j.val = i.val + 1) :
    ∃ B : ChainTuple p z.width, z.alpha B i = z.alpha L i ∧ z.beta B j = z.beta K j := by
  refine ⟨Function.update K i (L i),?_,?_⟩
  · funext a
    simp [alpha,localGrade]
  · funext b
    simp [beta,localGrade,show j ≠ i by omega]

/-- Equality criteria for the actual all-vertex survival probability.
The independent quantifiers over the two incident chains express the
extremal comparisons without introducing numerical optimization. -/
theorem local_equalities (h : z.Exact) (p : ℕ) [Fact p.Prime] :
    ∃ a f : ℕ, Count (Walk M p (multiple p M)) f ∧ 0 < f ∧ Count (survivors M p) a ∧
      (1 / (multinomial p (rankList z.width) : ℚ) = (a : ℚ) / f ↔
        ∀ i j : Fin d, j.val = i.val + 1 → ∀ L K : ChainTuple p z.width,
          z.beta K j (z.width j-1) ≤ z.alpha L i 1) ∧
      ((a : ℚ) / f = scheduleProbability p (rankList z.width) (z.meanPass p) ↔
        ∀ i j : Fin d, j.val = i.val + 1 → ∀ x ≤ z.width i, ∀ y ≤ z.width j,
          z.meanAt p i x < z.meanAt p j y →
            ∀ L K : ChainTuple p z.width, z.alpha L i x < z.beta K j y) ∧
      ((a : ℚ) / f = scheduleProbability p (rankList z.width) (z.avoids p) ↔
        ∀ i j : Fin d, j.val = i.val + 1 → vulnerable p z.gap i →
          ∀ L : ChainTuple p z.width,
            z.alpha L i (z.width i-1) < z.mean j ∧
              z.mean i + Real.logb 2 p < z.beta L j 1) := by
  obtain ⟨a,f,all,pos,good,_,_,_,rev,avg,out⟩ := z.mean_probability h p
  refine ⟨a,f,all,pos,good,rev.trans ?_,avg.trans ?_,out.trans ?_⟩
  · constructor
    · intro test i j adj L K
      obtain ⟨B,al,be⟩ := z.combine_endpoints L K i j adj
      rw [← al,← be]
      exact (z.reverse_local h B).mp (fun w hw => test w hw B) i j adj
    intro test w hw L
    exact (z.reverse_local h L).mpr (fun i j adj => test i j adj L L) w hw
  · constructor
    · intro test i j adj x hx y hy ok L K
      obtain ⟨B,al,be⟩ := z.combine_endpoints L K i j adj
      rw [← al,← be]
      exact (z.mean_local h B).mp (fun w hw => test w hw B) i j adj x hx y hy ok
    intro test w hw L
    exact (z.mean_local h L).mpr (fun i j adj x hx y hy ok =>
      test i j adj x hx y hy ok L L) w hw
  · constructor
    · intro test i j adj vul L
      exact (z.avoids_local h L).mp (fun w hw => test w hw L) i j adj vul
    intro test w hw L
    exact (z.avoids_local h L).mpr (fun i j adj vul => test i j adj vul L) w hw

end Persistence.Profile
