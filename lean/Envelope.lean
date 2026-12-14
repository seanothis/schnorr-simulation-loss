import AdaptiveVCV

/-! A continuation may stop before spending its remaining hash allowance.
The coefficient w discounts the target only on previously matched hits. -/
namespace ProjectB.TerminalLoss
noncomputable section

def cap (n u : ℕ) : ℝ := if u = 0 then (1:ℝ) / n else 1

def loss (k n : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0, u, w => (1 - w) * cap n u
  | s+1, u, w =>
    let b := loss k n s u w
    let c := loss k n s (u-1) (w/n)
    b + (u:ℝ) / k * (max b c - b)

lemma loss_step (k n s u : ℕ) (w : ℝ) : loss k n s u w ≤ loss k n (s+1) u w := by
  rw [loss]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_left _ _)))

lemma initial_le (k n s u : ℕ) (w : ℝ) :
    (1 - w) * cap n u ≤ loss k n s u w := by
  induction s with
  | zero => rw [loss]
  | succ s ih => exact ih.trans (loss_step k n s u w)

#print axioms loss_step
#print axioms initial_le
end
end ProjectB.TerminalLoss
