import Std

/-! Contact graphs on marked shells and a change of metric on D₁₂.

The inputs to the graph theorem are integer coefficients of pairings and
the two-embedding bound for every distinct pair. The geometric arguments
that classify invariant subspaces are separate from the arithmetic here.
-/
namespace LatticeFiltration.ContactGraphs

/-- At parameter m/n the cleared slack from contact is n*d - m*b.
For the marked shell, d = 72 - A and b = B. The hypotheses bound both
conjugates and put m/n strictly between the two real embeddings of √2. -/
theorem interior_slack (d b m n : Int)
    (hd : 0 ≤ d) (hb : 2 * (b*b) ≤ d*d)
    (hn : 0 < n) (hm : m*m < 2 * (n*n)) :
    0 ≤ n*d - m*b ∧ (n*d - m*b = 0 ↔ d = 0) := by
  by_cases h : b = 0
  · subst b
    by_cases hz : d = 0
    · simp [hz]
    · have hp := Int.mul_pos hn (show 0 < d by omega)
      simp only [Int.mul_zero]
      omega
  have bb : 0 < b*b := by
    by_cases hp : 0 < b
    · exact Int.mul_pos hp hp
    · have hneg : 0 < -b := by omega
      have prod := Int.mul_pos hneg hneg
      have eq : (-b)*(-b) = b*b := by grind
      rw [eq] at prod
      exact prod
  have nz : d ≠ 0 := by
    intro hz
    have bad : 2 * (b*b) ≤ 0 := by simpa [hz] using hb
    omega
  have strict : m*b < n*d := by
    by_cases hi : m*b < n*d
    · exact hi
    have nd := Int.mul_nonneg (show 0 ≤ n by omega) hd
    have nn := Int.mul_pos hn hn
    have first := Int.mul_pos (show 0 < 2*(n*n) - m*m by omega) bb
    have second := Int.mul_nonneg (show 0 ≤ n*n by omega)
      (show 0 ≤ d*d - 2*(b*b) by omega)
    have third := Int.mul_nonneg (show 0 ≤ m*b - n*d by omega)
      (show 0 ≤ m*b + n*d by omega)
    have identity : (2*(n*n) - m*m)*(b*b) + (n*n)*(d*d - 2*(b*b)) +
        (m*b - n*d)*(m*b + n*d) = 0 := by grind
    omega
  omega

variable {V : Type}

/-- Zero slack on distinct labels. No finiteness hypothesis is required. -/
def contact (A B : V → V → Int) (m n : Int) (i j : V) : Prop :=
  i ≠ j ∧ n * (72 - A i j) - m * B i j = 0

def bounded (A B : V → V → Int) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ 72 - A i j ∧
    2 * (B i j * B i j) ≤ (72 - A i j) * (72 - A i j)

/-- Equality of edge predicates, including all nonedges and the diagonal. -/
theorem graph_eq (A B : V → V → Int) (h : bounded A B)
    (m n : Int) (hn : 0 < n) (hm : m*m < 2 * (n*n)) :
    contact A B m n = fun i j => i ≠ j ∧ A i j = 72 := by
  funext i j
  by_cases hij : i = j
  · simp [contact, hij]
  · obtain ⟨hd, hb⟩ := h i j hij
    have eq := (interior_slack _ _ m n hd hb hn hm).2
    have zero : 72 - A i j = 0 ↔ A i j = 72 := by omega
    simp only [contact, eq, zero]

theorem same_contacts (A B : V → V → Int) (h : bounded A B) :
    contact A B 4 3 = contact A B 0 1 := by
  rw [graph_eq A B h 4 3 (by decide) (by decide),
      graph_eq A B h 0 1 (by decide) (by decide)]

/- The three coordinates in order are 7, 9 and 12. The block coordinates
(a,b,t) use e₇-e₁₂, e₉-e₁₂ and the orthogonal lift (1,1,-1). -/
abbrev Triple := Int × Int × Int

def assemble (p : Triple) : Triple :=
  (p.1 + p.2.2, p.2.1 + p.2.2, -p.1 - p.2.1 - p.2.2)

def splitTriple (p : Triple) : Triple :=
  let t := p.1 + p.2.1 + p.2.2
  (p.1 - t, p.2.1 - t, t)

theorem split_assemble (p : Triple) : splitTriple (assemble p) = p := by
  rcases p with ⟨a, b, t⟩
  simp only [assemble, splitTriple, Prod.mk.injEq]
  omega

theorem assemble_split (p : Triple) : assemble (splitTriple p) = p := by
  rcases p with ⟨x, y, z⟩
  simp only [assemble, splitTriple, Prod.mk.injEq]
  omega

/-- The other nine coordinates enter the parity condition only via their
sum u. The plane coordinates are free and the remaining condition is D₁₀. -/
theorem parity (u : Int) (p : Triple) :
    (2 ∣ u + (assemble p).1 + (assemble p).2.1 + (assemble p).2.2) ↔
    (2 ∣ u + p.2.2) := by
  simp only [assemble]
  omega

/-- Three times the squared length of the special triple at s = 4/3. -/
def norm3 (p : Triple) : Int :=
  3 * (p.1*p.1 + p.2.1*p.2.1 + p.2.2*p.2.2) + 4*p.2.2*(p.1 + p.2.1)

/-- The scaled A₂ plane and the unit-sum direction have no cross term. -/
theorem metric_split (a b t : Int) :
    norm3 (assemble (a,b,t)) = 2*(a*a - a*b + b*b) + t*t := by
  simp only [norm3, assemble]
  grind

/-- Strict comparison of (a/b)^(1/r) and (c/d)^(1/s), cleared of roots
and denominators. In the applications these are positive squared covolumes
and positive ranks. -/
def slopeLT (a b r c d s : Nat) : Prop :=
  a^s * d^r < c^r * b^s

theorem line_obstruction :
    norm3 (-1,-1,2) = 2 ∧ slopeLT 2 3 1 4 9 12 := by
  unfold slopeLT
  decide

theorem block_order :
    slopeLT 4 1 11 8 1 3 ∧ slopeLT 1 3 2 4 3 10 := by
  unfold slopeLT
  decide

/-- Assuming the two proper invariant candidates have been classified,
neither has smaller slope than the weighted D₁₀ quotient. -/
theorem quotient_test (a b r : Nat)
    (candidate : (a = 4 ∧ b = 1 ∧ r = 9) ∨ (a = 4 ∧ b = 3 ∧ r = 1)) :
    ¬ slopeLT a b r 4 3 10 := by
  rcases candidate with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> unfold slopeLT <;> decide

end LatticeFiltration.ContactGraphs
