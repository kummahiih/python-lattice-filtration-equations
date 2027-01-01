import Persistence.WordCount

/-! CCXXIX §5.2. Independence for arbitrary events on the complete
internal histories, with each history read on its own step numbers. -/
noncomputable section
namespace Persistence.Packing

open LatticeFiltration PrimeFlags
open scoped Classical

variable {p d : ℕ} {r : Fin d → ℕ}

theorem count_chain_exists (hp : PrimeFlags.Prime p) {r : ℕ} (P : Chains p (Fin r) → Prop) :
    ∃ n, Count P n := by
  obtain ⟨xs,nd,all,_⟩ := (all_fin hp r).card
  let f (x : {x // x ∈ xs}) : Chains p (Fin r) := ⟨x.val,(all _).mp x.property⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Chains p (Fin r) => z.val) h)
  have every (L : Chains p (Fin r)) : L ∈ xs.attach.map f :=
    List.mem_map.mpr ⟨⟨L.val,(all _).mpr L.property⟩,List.mem_attach _ _,rfl⟩
  exact ⟨_,count_predicate _ ((List.nodup_attach.mpr nd).map inj) every P⟩

theorem count_chain_family (hp : PrimeFlags.Prime p)
    (P : ∀ i, Chains p (Fin (r i)) → Prop) :
    ∃ n : Fin d → ℕ, ∀ i, Count (P i) (n i) :=
  by
    choose n h using fun i => count_chain_exists hp (P i)
    exact ⟨n,h⟩

private theorem count_finset {A : Type} {P : A → Prop} {n : ℕ} (h : Count P n) :
    ∃ s : Finset A, s.card = n ∧ ∀ x, x ∈ s ↔ P x := by
  obtain ⟨xs,nd,all,sz⟩ := h
  exact ⟨xs.toFinset,(List.toFinset_card_of_nodup nd).trans sz,
    fun x => List.mem_toFinset.trans (all x)⟩

/-- Summing over the interleaving leaves one Gaussian multinomial for
each tuple of passing internal chains. -/
theorem product_count (hp : PrimeFlags.Prime p) (P : ∀ i, Chains p (Fin (r i)) → Prop)
    {n : Fin d → ℕ} (h : ∀ i, Count (P i) (n i)) :
    Count (AmbientEvent hp (r:=r) (fun _ L => ∀ i, P i (L i)))
      ((∏ i, n i) * multinomial p (rankList r)) := by
  choose s card mem using fun i => count_finset (h i)
  let good (L : ChainTuple p r) := ∀ i, P i (L i)
  have prod : (tuples hp r).filter good = Fintype.piFinset s := by
    ext L
    simp only [Finset.mem_filter,mem_tuples,true_and,Fintype.mem_piFinset,mem,good]
  have size : ((tuples hp r).filter good).card = ∏ i, n i := by
    rw [prod,Fintype.card_piFinset]
    simp only [card]
  have terms (L : ChainTuple p r) :
      (∑ w ∈ schedules (rankList r) with good L, p ^ pairs w) =
        if good L then multinomial p (rankList r) else 0 := by
    by_cases ok : good L <;> simp [ok,word_normalization hp]
  have eq : wordTotal hp (r:=r) (fun _ L => good L) =
      (∏ i, n i) * multinomial p (rankList r) := by
    unfold wordTotal
    simp_rw [terms]
    rw [← Finset.sum_filter,Finset.sum_const_nat (fun _ _ => rfl),size]
  rw [← eq]
  exact count_words hp _

/-- Exact factorization under the uniform ambient experiment. No
condition on the global times of the events is imposed. -/
theorem product_probability (hp : PrimeFlags.Prime p)
    (P : ∀ i, Chains p (Fin (r i)) → Prop) {n : Fin d → ℕ}
    (h : ∀ i, Count (P i) (n i)) :
    ∃ c, Count (AmbientEvent hp (r:=r) (fun _ L => ∀ i, P i (L i))) c ∧
      (c : ℚ) / flags p (rankList r).sum = ∏ i, ((n i : ℚ) / flags p (r i)) := by
  refine ⟨_,product_count hp P h,?_⟩
  have pos : 0 < multinomial p (rankList r) := Nat.pos_of_ne_zero (fun e => by
    have := multinomial_normalization hp (rankList r)
    rw [e,Nat.mul_zero] at this
    exact (flags_positive hp _).ne this)
  rw [← multinomial_normalization hp,← tuple_card hp r,tuple_product hp]
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by exact_mod_cast pos.ne')]
  rw [Nat.cast_prod,Nat.cast_prod,Finset.prod_div_distrib]

end Persistence.Packing
