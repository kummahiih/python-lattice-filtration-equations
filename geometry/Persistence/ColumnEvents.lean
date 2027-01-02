import Persistence.SimplexPayment

/-! The two column events for the arbitrary-prime comparison in CCXXX §7. -/
namespace Persistence.Payment
open Module Submodule
variable {k h p : ℕ} [Fact p.Prime]

def Compete (m : ℕ) (R : ℕ → ℕ) (v : Fin k → Fin h → ZMod p) :=
  (∃ i, v i = 0) ∨ ∃ Y : Submodule (ZMod p) (Fin h → ZMod p),
    1 ≤ finrank (ZMod p) Y ∧ finrank (ZMod p) Y ≤ m ∧
    R (finrank (ZMod p) Y) ≤ {i | v i ∈ Y}.ncard

def Extra (v : Fin k → Fin h → ZMod p) :=
  (∃ i, v i = 0) ∨ ∑ i, v i = 0

end Persistence.Payment
