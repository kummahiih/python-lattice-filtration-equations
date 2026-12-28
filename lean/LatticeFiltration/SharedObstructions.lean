import LatticeFiltration.ConditionalOverlap

/-! Selection with overlapping costs. States may carry an independent family
and its local index witnesses. We assume bounds on the legal extensions,
not submodularity, independence of the choices, or a cost per translate. -/

namespace LatticeFiltration.SharedObstructions

open ConditionalOverlap

/-- Price of filling the last d missing dimensions, one at a time. -/
def budget (p : Nat → Rat) : Nat → Rat
  | 0 => 0
  | d+1 => budget p d + p (d+1)

/-- The price at the start of a jump pays for each dimension in that jump. -/
theorem jump {p : Nat → Rat} (anti : ∀ i j, i ≤ j → p j ≤ p i)
    {d e : Nat} (h : e ≤ d) :
    budget p e + p d * ((d : Rat) - e) ≤ budget p d := by
  induction d with
  | zero => have : e = 0 := by omega
            rw [this]; grind
  | succ d ih =>
    by_cases he : e = d+1
    · rw [he]; grind
    have le : e ≤ d := by omega
    have pos : 0 ≤ (d : Rat) - e := by
      have := Rat.natCast_le_natCast.mpr le
      grind
    have := Rat.mul_le_mul_of_nonneg_right (anti d (d+1) (by omega)) pos
    have := ih le
    rw [budget, Rat.natCast_add]
    grind

variable {S : Type}

/-- An average inequality suffices. The sum is over *extensions*, with
multiplicities allowed. At active states every listed extension gains rank.
One can first discard zero-gain moves of nonnegative cost. -/
theorem select (K : Kernel S) (missing : S → Nat) (cost : S → Rat)
    (target : Nat) (p : Nat → Rat) (anti : ∀ i j, i ≤ j → p j ≤ p i)
    (progress : ∀ x, target < missing x → ∀ y ∈ K.draw x, missing y < missing x)
    (price : ∀ x, target < missing x →
      K.step (fun y => cost y - cost x -
        p (missing x) * ((missing x : Rat) - missing y)) x ≤ 0)
    (x : S) :
    ∃ k y, K.Reaches k x y ∧ k ≤ missing x ∧ missing y ≤ target ∧
      cost y + budget p (missing y) ≤ cost x + budget p (missing x) := by
  by_cases done : missing x ≤ target
  · exact ⟨0, x, rfl, Nat.zero_le _, done, Rat.le_refl⟩
  have act : target < missing x := by omega
  let score := fun y => cost y - cost x - p (missing x) * ((missing x : Rat) - missing y)
  obtain ⟨y, ⟨z, hz, rfl⟩, h⟩ := K.exists_le_expect score x 1
  have good := Rat.le_trans h (price x act)
  have decrease := progress x act z hz
  obtain ⟨k, y, path, length, stop, total⟩ :=
    select K missing cost target p anti progress price z
  have charge := jump anti (Nat.le_of_lt decrease)
  refine ⟨k+1, y, ⟨z, hz, path⟩, by omega, stop, ?_⟩
  dsimp [score] at good
  grind
termination_by missing x

/-- A spread lower bound and a uniform block price imply the one-step
inequality, including when a cheaper relative certificate is used. -/
theorem spread_price {d e n D a C P c : Rat} (hD : 0 < D) (hn : 0 < n)
    (ha : a < d) (hC : 0 ≤ C) (charge : c ≤ n*C)
    (gain : n*(d-a) ≤ 2*D*(d-e)) (rate : 2*D*C = P*(d-a)) :
    e < d ∧ c ≤ P*(d-e) := by
  have pos := Rat.mul_pos hn (show 0 < d-a by grind)
  have diff : 0 < d-e := by
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_nonneg (Rat.le_of_lt hD) (show 0 ≤ e-d by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_right gain hC
  have := congrArg (· * (d-e)) rate
  have := Rat.mul_le_mul_of_nonneg_right charge (show 0 ≤ d-a by grind)
  refine ⟨by grind, ?_⟩
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (show 0 < c-P*(d-e) by grind) (show 0 < d-a by grind)
  grind

end LatticeFiltration.SharedObstructions
