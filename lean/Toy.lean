import Referee
open Taproot Taproot.BIP340Security ProjectB.Sharp

namespace Referee
instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
def coord (p : ZMod 5) : ZMod 5 := if p = 3 ∨ p = 4 then -p else p
def evenP (p : ZMod 5) : Bool := decide (p = 1 ∨ p = 2)
def liftP (r : ZMod 5) : Option (ZMod 5) := if evenP r then some r else none

/-- Finite cyclic model of the exact abstract interface. -/
def tiny : Curve 5 (ZMod 5) (ZMod 5) where
  G := 1
  G_ne_zero := by decide
  order_G := by decide
  x := coord
  hasEvenY := evenP
  liftX := liftP
  x_neg := by decide
  hasEvenY_neg := by decide
  liftX_x := by decide
  liftX_spec := by decide

theorem twoSlots : Fintype.card (EvenNonce tiny) = 2 := by
  have hh := two_mul_card_evenNonce tiny
  omega

/-- Concrete nonvacuity, one available message, all signing budgets. -/
theorem one_message (s : ℕ) :
    ∃ A : Caller tiny Unit, Bounded tiny A s 2 ∧ strong tiny A = 1 ∧
      simulated tiny A = 1 - value 2 5 s 2 1 ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        strong tiny A - w * simulated tiny A = value 2 5 s 2 w := by
  simpa only [twoSlots] using
    simultaneous tiny () s 2 le_rfl (by rw [twoSlots])

#print axioms Referee.twoSlots
#print axioms Referee.one_message
end Referee
