import LatticeFiltration.TensorBounds

/-!
CCXII. A finite alternative for comparison equations. A derived row is
a list of original row indices, so an eliminated inequality still has a
certificate in the original coordinates. Multiplicities are unrestricted.
-/
namespace LatticeFiltration.TensorAlternative

variable {V I : Type}

/-- Total coefficient or right hand side of a list of requests. -/
def total (f : I → Int) (r : List I) : Int := (r.map f).sum

/-- Left side minus the required margin, summed over the indicated rows. -/
def slack (a : V → I → Int) (b : I → Int) (x : V → Rat) : List V → List I → Rat
  | [], r => -((total b r : Int) : Rat)
  | v :: vs, r => (total (a v) r : Rat) * x v + slack a b x vs r

/-- One unknown per coordinate. A strict comparison uses margin one. -/
def Feasible (vs : List V) (rows : List I) (a : V → I → Int) (b : I → Int) : Prop :=
  ∃ x : V → Rat, ∀ i ∈ rows, 0 ≤ slack a b x vs [i]

def Obstruction (vs : List V) (rows : List I) (a : V → I → Int) (b : I → Int) : Prop :=
  ∃ r : List I, (∀ i ∈ r, i ∈ rows) ∧ (∀ v ∈ vs, total (a v) r = 0) ∧ 0 < total b r

private theorem total_append (f : I → Int) (r s : List I) :
    total f (r ++ s) = total f r + total f s := by
  simp [total]

private theorem slack_append (a : V → I → Int) (b : I → Int) (x : V → Rat)
    (vs : List V) (r s : List I) :
    slack a b x vs (r ++ s) = slack a b x vs r + slack a b x vs s := by
  induction vs with
  | nil => simp only [slack, total_append, Rat.intCast_add, Rat.neg_add]
  | cons v vs ih =>
    simp only [slack, total_append, Rat.intCast_add, Rat.add_mul, ih, Rat.add_assoc]
    rw [Rat.add_left_comm ((total (a v) s : Rat) * x v)]

private theorem slack_empty (a : V → I → Int) (b : I → Int) (x : V → Rat) (vs : List V) :
    slack a b x vs [] = 0 := by
  induction vs with
  | nil => simp [slack, total]
  | cons v vs ih => simp [slack, total, ih, Rat.add_zero]

private def copies (r : List I) : Nat → List I
  | 0 => []
  | n + 1 => copies r n ++ r

private theorem total_copies (f : I → Int) (r : List I) (n : Nat) :
    total f (copies r n) = (n : Int) * total f r := by
  induction n with
  | zero => simp [copies, total]
  | succ n ih => simp [copies, total_append, ih, Int.add_mul]

private theorem slack_copies (a : V → I → Int) (b : I → Int) (x : V → Rat)
    (vs : List V) (r : List I) (n : Nat) :
    slack a b x vs (copies r n) = ((n : Int) : Rat) * slack a b x vs r := by
  induction n with
  | zero => simp [copies, slack_empty]
  | succ n ih =>
    have next : ((n.succ : Nat) : Int) = (n : Int) + 1 := by omega
    rw [copies, slack_append, ih, next, Rat.intCast_add, Rat.add_mul,
        Rat.intCast_one, Rat.one_mul]

private def mix (f : I → Int) (r s : List I) : List I :=
  copies r (-total f s).toNat ++ copies s (total f r).toNat

private theorem mix_zero (f : I → Int) (r s : List I)
    (hr : 0 < total f r) (hs : total f s < 0) : total f (mix f r s) = 0 := by
  have p : ((total f r).toNat : Int) = total f r := by omega
  have q : ((-total f s).toNat : Int) = -total f s := by omega
  rw [mix, total_append, total_copies, total_copies, p, q, Int.neg_mul,
      Int.mul_comm (total f s)]
  omega

private theorem slack_mix (a : V → I → Int) (b : I → Int) (x : V → Rat)
    (vs : List V) (f : I → Int) (r s : List I)
    (hr : 0 < total f r) (hs : total f s < 0) :
    slack a b x vs (mix f r s) =
      ((-total f s : Int) : Rat) * slack a b x vs r +
      (total f r : Rat) * slack a b x vs s := by
  have p : ((total f r).toNat : Int) = total f r := by omega
  have q : ((-total f s).toNat : Int) = -total f s := by omega
  rw [mix, slack_append, slack_copies, slack_copies, p, q]

/-- Keep the rows independent of this coordinate. Combine each lower
bound with each upper bound using positive integral multiplicities. -/
private def eliminate (f : I → Int) (pool : List (List I)) : List (List I) :=
  pool.filter (fun r => total f r == 0) ++
  (pool.filter (fun r => decide (0 < total f r))).flatMap fun r =>
    (pool.filter (fun s => decide (total f s < 0))).map (mix f r)

private theorem mem_eliminate (f : I → Int) (pool : List (List I)) (t : List I) :
    t ∈ eliminate f pool ↔
    (t ∈ pool ∧ total f t = 0) ∨
    ∃ r, (r ∈ pool ∧ 0 < total f r) ∧
      ∃ s, (s ∈ pool ∧ total f s < 0) ∧ mix f r s = t := by
  simp [eliminate]

private structure Closed (P : List I → Prop) : Prop where
  empty : P []
  append : ∀ r s, P r → P s → P (r ++ s)

private theorem closed_copies {P : List I → Prop} (h : Closed P) (r : List I)
    (hr : P r) (n : Nat) : P (copies r n) := by
  induction n with
  | zero => exact h.empty
  | succ _ ih => exact h.append _ _ ih hr

private theorem slack_congr (a : V → I → Int) (b : I → Int) (x y : V → Rat)
    (vs : List V) (r : List I) (h : ∀ v ∈ vs, x v = y v) :
    slack a b x vs r = slack a b y vs r := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [slack, slack, h v (by simp), ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

/-- P records membership in the original input and balance in all
coordinates already eliminated. -/
private theorem solve (a : V → I → Int) (b : I → Int) (vs : List V) (nd : vs.Nodup)
    (pool : List (List I)) (P : List I → Prop) (closed : Closed P)
    (good : ∀ r ∈ pool, P r)
    (bound : ∀ r, P r → (∀ v ∈ vs, total (a v) r = 0) → total b r ≤ 0) :
    ∃ x : V → Rat, ∀ r ∈ pool, 0 ≤ slack a b x vs r := by
  classical
  induction vs generalizing P pool with
  | nil =>
    refine ⟨fun _ => 0, fun r hr => ?_⟩
    rw [slack, ← Rat.intCast_neg, Rat.intCast_nonneg]
    have := bound r (good r hr) (by simp)
    omega
  | cons v vs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    let Q := fun r => P r ∧ total (a v) r = 0
    have cq : Closed Q := by
      refine ⟨⟨closed.empty, by simp [total]⟩, ?_⟩
      rintro r s ⟨pr, zr⟩ ⟨ps, zs⟩
      exact ⟨closed.append r s pr ps, by rw [total_append, zr, zs, Int.add_zero]⟩
    have gq : ∀ t ∈ eliminate (a v) pool, Q t := by
      intro t ht
      rcases (mem_eliminate _ _ _).mp ht with ⟨h, z⟩ | ⟨r, ⟨hr, kp⟩, s, ⟨hs, kn⟩, rfl⟩
      · exact ⟨good t h, z⟩
      · exact ⟨closed.append _ _ (closed_copies closed r (good r hr) _)
          (closed_copies closed s (good s hs) _), mix_zero _ _ _ kp kn⟩
    have bq : ∀ t, Q t → (∀ w ∈ vs, total (a w) t = 0) → total b t ≤ 0 := by
      rintro t ⟨pt, z⟩ rest
      apply bound t pt
      intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact z
      · exact rest w h
    obtain ⟨x, hx⟩ := ih tail _ Q cq gq bq
    have zero : ∀ r ∈ pool, total (a v) r = 0 → 0 ≤ slack a b x vs r :=
      fun r hr z => hx r ((mem_eliminate _ _ _).mpr (Or.inl ⟨hr, z⟩))
    have pair : ∀ r ∈ pool, ∀ s ∈ pool, 0 < total (a v) r → total (a v) s < 0 →
        0 ≤ ((-total (a v) s : Int) : Rat) * slack a b x vs r +
          (total (a v) r : Rat) * slack a b x vs s := by
      intro r hr s hs kp kn
      rw [← slack_mix a b x vs (a v) r s kp kn]
      exact hx _ ((mem_eliminate _ _ _).mpr (Or.inr ⟨r, ⟨hr, kp⟩, s, ⟨hs, kn⟩, rfl⟩))
    obtain ⟨t, ht⟩ := TensorBounds.extend pool (total (a v)) (slack a b x vs) zero pair
    let y := fun w => if w = v then t else x w
    have same : ∀ w ∈ vs, y w = x w := by
      intro w hw
      have ne : w ≠ v := fun eq => absent (eq ▸ hw)
      simp [y, ne]
    refine ⟨y, fun r hr => ?_⟩
    rw [slack, slack_congr _ _ _ _ _ _ same, show y v = t by simp [y]]
    exact ht r hr

/-- For any finite integer matrix, a rational solution exists exactly
when no list of rows cancels all columns and demands a positive margin. -/
theorem feasible_iff (vs : List V) (nd : vs.Nodup) (rows : List I)
    (a : V → I → Int) (b : I → Int) :
    Feasible vs rows a b ↔ ¬Obstruction vs rows a b := by
  constructor
  · rintro ⟨x, hx⟩ ⟨r, allowed, bal, pos⟩
    have nn : ∀ s : List I, (∀ i ∈ s, i ∈ rows) → 0 ≤ slack a b x vs s := by
      intro s
      induction s with
      | nil => intro _; rw [slack_empty]; exact Rat.le_refl
      | cons i s ih =>
        intro h
        rw [show i :: s = [i] ++ s by rfl, slack_append]
        exact Rat.add_nonneg (hx i (h i (by simp))) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    have eq : ∀ ws : List V, (∀ v ∈ ws, total (a v) r = 0) →
        slack a b x ws r = -((total b r : Int) : Rat) := by
      intro ws
      induction ws with
      | nil => intro _; rfl
      | cons v ws ih =>
        intro h
        rw [slack, h v (by simp), Rat.intCast_zero, Rat.zero_mul, Rat.zero_add]
        exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have h := nn r allowed
    rw [eq vs bal, ← Rat.intCast_neg, Rat.intCast_nonneg] at h
    omega
  · intro no
    let P := fun r : List I => ∀ i ∈ r, i ∈ rows
    have closed : Closed P := by
      refine ⟨by simp [P], ?_⟩
      intro r s hr hs i hi
      exact (List.mem_append.mp hi).elim (hr i) (hs i)
    have good : ∀ r ∈ rows.map (fun i => [i]), P r := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      simpa [P] using hi
    have bound : ∀ r, P r → (∀ v ∈ vs, total (a v) r = 0) → total b r ≤ 0 := by
      intro r valid bal
      exact Int.le_of_not_gt fun h => no ⟨r, valid, bal, h⟩
    obtain ⟨x, hx⟩ := solve a b vs nd _ P closed good bound
    exact ⟨x, fun i hi => hx [i] (List.mem_map.mpr ⟨i, hi, rfl⟩)⟩

/-- Indicators record which factor labels occur at each endpoint.
Each variable represents a label together with the factor it belongs to. -/
def change (src dst : I → V → Bool) (v : V) (i : I) : Int :=
  (if dst i v then 1 else 0) - (if src i v then 1 else 0)

def margin (strict : I → Bool) (i : I) : Int := if strict i then 1 else 0

private theorem total_change (src dst : I → V → Bool) (v : V) (r : List I) :
    total (change src dst v) r =
      (r.countP (fun i => dst i v) : Int) - (r.countP (fun i => src i v) : Int) := by
  induction r with
  | nil => simp [total]
  | cons i r ih =>
    rw [show i :: r = [i] ++ r by rfl, total_append, ih]
    cases hd : dst i v <;> cases hs : src i v <;>
      simp [total, change, hd, hs] <;> omega

private theorem total_margin (strict : I → Bool) (r : List I) :
    total (margin strict) r = (r.countP strict : Int) := by
  induction r with
  | nil => simp [total]
  | cons i r ih =>
    rw [show i :: r = [i] ++ r by rfl, total_append, ih]
    cases h : strict i <;> simp [total, margin, h] <;> omega

/-- Every finite list of weak or strict requests admits rational label
scores with unit strict margins iff each balanced sublist with arbitrary
repetition contains only weak requests. Include a tie in both directions. -/
theorem tensor_iff (vs : List V) (nd : vs.Nodup) (rows : List I)
    (src dst : I → V → Bool) (strict : I → Bool) :
    Feasible vs rows (change src dst) (margin strict) ↔
    ∀ r : List I, (∀ i ∈ r, i ∈ rows) →
      (∀ v ∈ vs, r.countP (fun i => src i v) = r.countP (fun i => dst i v)) →
      ∀ i ∈ r, strict i = false := by
  rw [feasible_iff vs nd]
  constructor
  · intro no r allowed bal
    have zero : r.countP strict = 0 := by
      apply Classical.byContradiction
      intro pos
      apply no
      refine ⟨r, allowed, ?_, ?_⟩
      · intro v hv
        rw [total_change, bal v hv]
        omega
      · rw [total_margin]
        omega
    simpa using List.countP_eq_zero.mp zero
  · rintro h ⟨r, allowed, bal, pos⟩
    have same : ∀ v ∈ vs, r.countP (fun i => src i v) = r.countP (fun i => dst i v) := by
      intro v hv
      have eq := bal v hv
      rw [total_change] at eq
      omega
    have zero : r.countP strict = 0 := List.countP_eq_zero.mpr (by simpa using h r allowed same)
    rw [total_margin, zero] at pos
    omega

end LatticeFiltration.TensorAlternative
