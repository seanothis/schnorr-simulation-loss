import Strict
import ComposeWin

/-! Compare the two penalties in the actual extended nonnegative real type.
A strict inequality here need not yield a strict gain after truncation. -/
open Taproot Taproot.BIP340Security
open scoped ENNReal
namespace ProjectB.TerminalLoss
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E]
    [DecidableEq E] (C : Curve n E X)

theorem penalty_comparison (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C)) :
    winPenalty C s h ≤ penalty C s h ∧
    (winPenalty C s h < penalty C s h ↔ 0 < h ∧ h ≤ s) := by
  let k := Fintype.card (EvenNonce C)
  have hn := (Fact.out : n.Prime).two_le
  have cmp := loss_comparison k n s h Fintype.card_pos hn hh
  have hz : 0 ≤ loss k n s h 1 := by simpa using initial_le k n s h 1
  unfold winPenalty penalty
  refine ⟨ENNReal.ofReal_le_ofReal cmp.1, ?_⟩
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hz, ENNReal.toReal_ofReal (hz.trans cmp.1)]
  exact cmp.2

#print axioms penalty_comparison
end
end ProjectB.TerminalLoss
