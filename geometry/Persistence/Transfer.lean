import Persistence.TransferColumns

/-!
CCXXX §7. Compare competing failures by counting pairs of complete
histories and full-rank column tuples with the same residual kernel.
Neither comparison event on columns has to be invariant under a
change of basis in the target.
-/
noncomputable section
namespace Persistence.Payment
open LatticeFiltration PrimeFlags FlagRepresentatives FiniteIncidence Module Submodule

private theorem finite_count {X : Type} [Finite X] (P : X → Prop) :
    Count P {x | P x}.ncard := by
  let s := {x | P x}
  have fin := s.toFinite
  refine ⟨fin.toFinset.toList,Finset.nodup_toList _,?_,?_⟩
  · intro x
    rw [Finset.mem_toList,Set.Finite.mem_toFinset]
    exact Iff.rfl
  rw [Finset.length_toList,Set.ncard_eq_toFinset_card s fin]

private theorem pair_count {X Y : Type} {P : X → Prop} {R : X → Y → Prop} {m n : ℕ}
    (c : Count P m) (fiber : ∀ x, P x → Count (R x) n) :
    Count (fun w : X × Y => P w.1 ∧ R w.1 w.2) (m*n) := by
  let Q (x : X) (w : X × Y) := w.1 = x ∧ R x w.2
  have slice (x : X) (hx : P x) : Count (Q x) n := by
    obtain ⟨ys,nd,all,size⟩ := fiber x hx
    refine ⟨ys.map (Prod.mk x),nd.map (fun _ _ h => (Prod.mk.inj h).2),?_,?_⟩
    · rintro ⟨a,b⟩
      simp only [List.mem_map,all,Prod.mk.injEq,Q]
      exact ⟨fun ⟨y,h,e,d⟩ => ⟨e.symm,d ▸ h⟩,fun ⟨e,h⟩ => ⟨b,h,e.symm,rfl⟩⟩
    rw [List.length_map,size]
  apply (c.fibers slice (fun _ _ _ _ _ a b => a.1.symm.trans b.1)).congr
  intro w
  exact ⟨fun ⟨x,h,e,r⟩ => e.symm ▸ And.intro h r,fun h => ⟨w.1,h.1,rfl,h.2⟩⟩

private theorem swap_count {X Y : Type} {P : X × Y → Prop} {n : ℕ}
    (c : Count P n) : Count (fun w : Y × X => P w.swap) n := by
  obtain ⟨xs,nd,all,size⟩ := c
  refine ⟨xs.map Prod.swap,nd.map Prod.swap_injective,?_,by rw [List.length_map,size]⟩
  intro w
  rw [List.mem_map]
  exact ⟨fun ⟨z,h,e⟩ => by rw [← e]; exact (all _).mp h,
    fun h => ⟨w.swap,(all _).mpr h,Prod.swap_swap _⟩⟩

/-- Each history has g partners and each admissible tuple has f
partners. Compare the failure counts in this common experiment. -/
private theorem compare_pairs {X Y : Type} [Finite X] [Finite Y]
    (S C : X → Prop) {s c : ℕ} (cs : Count S s) (cc : Count C c)
    (F A B : Y → Prop) (R : X → Y → Prop) {g f : ℕ} (pos : 0 < g)
    (left : ∀ x, Count (fun y => F y ∧ R x y) g)
    (right : ∀ y, F y → Count (fun x => R x y) f)
    (incl : ∀ x y, F y → R x y → (¬C x → A y) ∧ (B y → ¬S x))
    (counts : {y | F y ∧ A y}.ncard ≤ {y | F y ∧ B y}.ncard) : s ≤ c := by
  have hc := finite_count (fun x => ¬C x)
  have hs := finite_count (fun x => ¬S x)
  have cols (D : Y → Prop) := swap_count (pair_count (R:=fun y x => R x y)
    (finite_count (fun y => F y ∧ D y)) (fun y h => right y h.1))
  have a := (pair_count (R:=fun x y => F y ∧ R x y) hc (fun x _ => left x)).subset_le
    (cols A) (fun w h => ⟨⟨h.2.1,(incl _ _ h.2.1 h.2.2).1 h.1⟩,h.2.2⟩)
  have b := (cols B).subset_le
    (pair_count (R:=fun x y => F y ∧ R x y) hs (fun x _ => left x))
    (fun w h => ⟨(incl _ _ h.1.1 h.2).2 h.1.2,h.1.1,h.2⟩)
  have cmp := Nat.le_of_mul_le_mul_right (a.trans ((Nat.mul_le_mul_right f counts).trans b)) pos
  have sum := (cc.disjoint hc (fun _ x nx => nx x)).unique
    ((cs.disjoint hs (fun _ x nx => nx x)).congr (by
      intro x
      exact iff_of_true (Classical.em _) (Classical.em _)))
  omega

variable {p k h : ℕ} [Fact p.Prime]

private theorem finite_tuple (p k : ℕ) [Fact p.Prime] :
    Finite (ChainTuple p ![1,k]) := by
  let _ : ∀ i, Finite (Chains p (Fin (![1,k] i))) := by
    intro i
    obtain ⟨xs,_,all,_⟩ := (all_fin (prime p) (![1,k] i)).card
    exact (Set.finite_coe_iff (s := {x | Valid p (Fin (![1,k] i)) x})).mpr
      (xs.finite_toSet.subset fun x h => (all x).mpr h)
  exact Pi.finite

/-- Transfer a comparison of full-rank column counts at time h to
a comparison of the two survival counts on actual internal chains. -/
theorem transfer (le : h ≤ k) (S C : ChainTuple p ![1,k] → Prop)
    (s c : ℕ) (cs : Count S s) (cc : Count C c)
    (A B : (Fin k → Fin h → ZMod p) → Prop)
    (incl : ∀ (L : ChainTuple p ![1,k]) (v : Fin k → Fin h → ZMod p),
      span (ZMod p) (Set.range v) = ⊤ →
      residualSpace (LinearEquiv.refl (ZMod p) (Fin k → ZMod p)) (observe (prime p) (L 1)) h =
        LinearMap.ker ((Pi.basisFun (ZMod p) (Fin k)).constr (ZMod p) v) →
      (¬C L → A v) ∧ (B v → ¬S L))
    (counts : {v | span (ZMod p) (Set.range v) = ⊤ ∧ A v}.ncard ≤
      {v | span (ZMod p) (Set.range v) = ⊤ ∧ B v}.ncard) : s ≤ c := by
  let _ := finite_tuple p k
  let e := LinearEquiv.refl (ZMod p) (Fin k → ZMod p)
  let R (L : ChainTuple p ![1,k]) (v : Fin k → Fin h → ZMod p) :=
    residualSpace e (observe (prime p) (L 1)) h =
      LinearMap.ker ((Pi.basisFun (ZMod p) (Fin k)).constr (ZMod p) v)
  exact compare_pairs S C cs cc (fun v => span (ZMod p) (Set.range v) = ⊤) A B R
    (aut_positive p h) (fun L => column_count le _ (residual_rank e _ le))
    (fun v full => tuple_residual_count e _ le (kernel_rank v full)) incl counts

end Persistence.Payment
