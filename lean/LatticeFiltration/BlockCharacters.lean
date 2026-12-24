import Std

/-!
DSP V. Integer streams, with acceptance at n depending on n blocks.
The polar criterion uses arbitrary simultaneous terminal tests. Equality
after integral output mixing uses tower inclusion and stable head images.
No quotient-group classification or Smith decomposition is assumed here.
-/
namespace LatticeFiltration.BlockCharacters

abbrev Word (m : Nat) := Nat → Fin m → Int

variable {m : Nat}

def shift (x : Word m) : Word m
  | 0 => fun _ => 0
  | i+1 => x i

def minus (x y : Word m) : Word m := fun i j => x i j - y i j

def tail (x : Word m) : Word m := fun i => x (i+1)

theorem split {x y : Word m} (h : x 0 = y 0) :
    minus x y = shift (tail (minus x y)) := by
  funext i j
  cases i with
  | zero => simp [minus, shift, h]
  | succ i => rfl

variable {K L : Nat → Word m → Prop}

structure Tower (K : Nat → Word m → Prop) : Prop where
  empty : ∀ x, K 0 x
  shorten : ∀ n x, K (n+1) x → K n x
  leading : ∀ n x, K (n+1) (shift x) ↔ K n x
  translate : ∀ n x y, K n y → (K n (minus x y) ↔ K n x)

theorem stable_iff_prefix (n : Nat)
    (leading : ∀ x, K (n+1) (shift x) ↔ K n x) :
    (∀ x, K (n+1) x → K (n+1) (shift x)) ↔
    (∀ x, K (n+1) x → K n x) := by
  simp only [leading]

theorem Tower.stable (h : Tower K) (n : Nat) (x : Word m) (hx : K n x) :
    K n (shift x) := by
  cases n with
  | zero => exact h.empty _
  | succ n => exact (h.leading n x).mpr (h.shorten n x hx)

theorem Tower.nil (h : Tower K) (n : Nat) (x : Word m) :
    K n (Nat.repeat shift n x) := by
  induction n with
  | zero => exact h.empty x
  | succ n ih => exact (h.leading n _).mpr ih

/-- All terminal tests on each successive delay, including the original word. -/
def Pass (n : Nat) (test : Word m → Prop) (x : Word m) :=
  ∀ j, j < n → test (Nat.repeat shift j x)

/-- A terminal test must vanish on K and separate the preimage of
ker(delay) in the input quotient. This gives both directions, independently
of how the tests are presented. -/
theorem Tower.polar_iff (h : Tower K) (n : Nat) (pos : 0 < n)
    (test : Word m → Prop) :
    (∀ x, K n x ↔ Pass n test x) ↔
    (∀ x, K n x → test x) ∧ (∀ x, K n (shift x) → test x → K n x) := by
  constructor
  · intro fit
    refine ⟨fun x hx => (fit x).mp hx 0 pos, ?_⟩
    intro x hx ht
    apply (fit x).mpr
    intro j hj
    cases j with
    | zero => exact ht
    | succ j =>
      have move (k : Nat) : Nat.repeat shift (k+1) x = Nat.repeat shift k (shift x) := by
        induction k with
        | zero => rfl
        | succ k ih => exact congrArg shift ih
      rw [move]
      exact (fit _).mp hx _ (by omega)
  · rintro ⟨vanish, detect⟩ x
    constructor
    · intro hx j hj
      clear hj
      apply vanish
      induction j with
      | zero => exact hx
      | succ j ih => exact h.stable n _ ih
    · intro ht
      have descend (r j : Nat) (he : j+r=n) : K n (Nat.repeat shift j x) := by
        induction r generalizing j with
        | zero => rw [show j = n by omega]; exact h.nil n x
        | succ r ih => exact detect _ (ih (j+1) (by omega)) (ht j (by omega))
      exact descend n 0 (by omega)

/-- The projection onto first blocks at N already equals every later
first-block image. No assumption on extending other prefixes. -/
def StableHead (K : Nat → Word m → Prop) (N : Nat) : Prop :=
  ∀ n, N ≤ n → ∀ x, K N x → ∃ y, K n y ∧ x 0 = y 0

/-- For example, L tests integer combinations of the outputs of K.
It suffices to check this weaker observation at one stable horizon. -/
theorem equality_of_inclusion (h : Tower K) (g : Tower L)
    (inc : ∀ n x, K n x → L n x) (N : Nat) (stable : StableHead K N)
    (check : ∀ x, L N x → K N x) (n : Nat) (x : Word m) : K n x ↔ L n x := by
  refine ⟨inc n x, ?_⟩
  have above (k : Nat) (z : Word m) (hz : L (N+k) z) : K (N+k) z := by
    induction k generalizing z with
    | zero => exact check z hz
    | succ k ih =>
      have project (j : Nat) (hj : L (N+j) z) : L N z := by
        induction j with
        | zero => exact hj
        | succ j prev => exact prev (g.shorten _ _ hj)
      obtain ⟨y,hy,hy0⟩ := stable (N+k+1) (by omega) z (check z (project _ hz))
      have diff := (g.translate _ _ _ (inc _ _ hy)).mpr hz
      rw [Nat.add_succ, ← h.translate _ _ _ hy, split hy0, h.leading]
      rw [split hy0, g.leading] at diff
      exact ih _ diff
  have below (k a : Nat) (ha : a+k=N) (z : Word m) : L a z → K a z := by
    induction k generalizing a z with
    | zero => simp at ha; subst a; exact check z
    | succ k ih =>
      rw [← g.leading, ← h.leading]
      exact ih (a+1) (by omega) _
  by_cases hn : n ≤ N
  · exact below (N-n) n (by omega) x
  · have step := above (n-N) x
    rwa [show N + (n-N) = n by omega] at step

/-- Lift precisely prescribed rows through a commuting surjection.
Once generating *classes* upstairs have been selected, their representatives
can be corrected by adjoint shifts without changing those classes. -/
theorem correct_lifts {W V Q : Type} [Add W] [Add V] {k : Nat}
    (drop : W → V) (J : W → W) (j : V → V) (q : W → Q)
    (onto : ∀ v, ∃ w, drop w = v)
    (add : ∀ a b, drop (a+b) = drop a + drop b)
    (commute : ∀ a, drop (J a) = j (drop a))
    (kill : ∀ a b, q (a + J b) = q a)
    (w : Fin k → W) (v : Fin k → V)
    (modShift : ∀ i, ∃ z, v i = drop (w i) + j z) :
    ∃ u : Fin k → W, (∀ i, drop (u i) = v i) ∧ (∀ i, q (u i) = q (w i)) := by
  have lift (i : Fin k) : ∃ a, drop a = v i ∧ q a = q (w i) := by
    obtain ⟨z,hz⟩ := modShift i
    obtain ⟨b,rfl⟩ := onto z
    exact ⟨w i + J b, by rw [add, commute, hz], kill _ _⟩
  exact ⟨fun i => Classical.choose (lift i),
    fun i => (Classical.choose_spec (lift i)).1, fun i => (Classical.choose_spec (lift i)).2⟩

/-- Uniform lifting, conditional on the finite generator lifting step
on quotient classes. This constructs coherent *character* tuples, before
the final independent choice of rational representatives. -/
theorem uniform_classes {k : Nat} {W Q : Nat → Type} [∀ n, Add (W n)]
    (drop : ∀ n, W (n+1) → W n) (J : ∀ n, W n → W n) (q : ∀ n, W n → Q n)
    (good : ∀ n, (Fin k → Q n) → Prop)
    (onto : ∀ n v, ∃ w, drop n w = v)
    (add : ∀ n a b, drop n (a+b) = drop n a + drop n b)
    (commute : ∀ n a, drop n (J (n+1) a) = J n (drop n a))
    (kill : ∀ n a b, q n (a + J n b) = q n a)
    (grow : ∀ n (v : Fin k → W n), good n (fun i => q n (v i)) →
      ∃ w : Fin k → W (n+1), good (n+1) (fun i => q (n+1) (w i)) ∧
        ∀ i, ∃ z, v i = drop n (w i) + J n z)
    (root : Fin k → W 0) (initial : good 0 (fun i => q 0 (root i))) :
    ∃ path : ∀ n, Fin k → W n, path 0 = root ∧
      (∀ n, good n (fun i => q n (path n i))) ∧
      (∀ n i, drop n (path (n+1) i) = path n i) := by
  let Bank := fun n => {v : Fin k → W n // good n (fun i => q n (v i))}
  have step (n : Nat) (v : Bank n) :
      ∃ u : Bank (n+1), ∀ i, drop n (u.val i) = v.val i := by
    obtain ⟨w, hw, hmod⟩ := grow n v.val v.property
    obtain ⟨u, hu, he⟩ := correct_lifts (drop n) (J (n+1)) (J n) (q (n+1))
      (onto n) (add n) (commute n) (kill (n+1)) w v.val hmod
    have hg : good (n+1) (fun i => q (n+1) (u i)) := by
      rw [funext he]
      exact hw
    exact ⟨⟨u, hg⟩, hu⟩
  let path : ∀ n, Bank n := Nat.rec (motive := Bank) ⟨root, initial⟩
    (fun n v => Classical.choose (step n v))
  exact ⟨fun n => (path n).val, rfl, fun n => (path n).property,
    fun n => Classical.choose_spec (step n (path n))⟩

end LatticeFiltration.BlockCharacters
