import Envelope

/-!
Sharpness only with respect to a specified family of scalar inequalities.
No claim of a converse for the VCVio games is used or proved.
-/
namespace ProjectB.TerminalLoss
noncomputable section

/-- A scalar certificate covers the terminal payoff and every mixture
permitted by the bound on the conditional probability of a new hit. -/
def Certificate (k n : ℕ) (F : ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∀ u, u ≤ k → ∀ w, 0 ≤ w → w ≤ 1 → (1-w)*cap n u ≤ F 0 u w) ∧
  (∀ s u, u ≤ k → ∀ w, 0 ≤ w → w ≤ 1 → ∀ p : ℝ, 0 ≤ p → p ≤ (u:ℝ)/k →
    (1-p)*F s u w + p*F s (u-1) (w/n) ≤ F (s+1) u w)

theorem loss_certificate (k n : ℕ) : Certificate k n (loss k n) := by
  constructor
  · intro u _ w _ _
    rw [loss]
  · intro s u _ w _ _ p hp hq
    let b := loss k n s u w
    let c := loss k n s (u-1) (w/n)
    rw [loss]
    calc
      (1-p)*b + p*c = b + p*(c-b) := by ring
      _ ≤ b + p*(max b c-b) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (show c - b ≤ max b c - b by linarith [le_max_right b c]) hp)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hq
        (sub_nonneg.mpr (le_max_left b c)))

/-- Least certificate in this class. Only the two endpoint probabilities,
zero and u/k, are needed for the converse. -/
theorem loss_least (k n : ℕ) (hk : 0 < k) (hn : 1 ≤ n)
    (F : ℕ → ℕ → ℝ → ℝ) (hF : Certificate k n F) (s u : ℕ) (hu : u ≤ k)
    (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) : loss k n s u w ≤ F s u w := by
  induction s generalizing u w with
  | zero =>
    rw [loss]
    exact hF.1 u hu w hw hw'
  | succ s ih =>
    have hq : (u:ℝ)/k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hu)
    have h0 : 0 ≤ (u:ℝ)/k := by positivity
    have hc : w/(n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
      (hw'.trans (by exact_mod_cast hn))
    have ihb := ih u hu w hw hw'
    have ihc := ih (u-1) (by omega) (w/n) (by positivity) hc
    let b := loss k n s u w
    let c := loss k n s (u-1) (w/n)
    rw [loss]
    rcases le_total c b with h | h
    · rw [max_eq_left h, sub_self, mul_zero, add_zero]
      exact ihb.trans (by simpa using hF.2 s u hu w hw hw' 0 le_rfl h0)
    · rw [max_eq_right h]
      calc
        b + (u:ℝ)/k * (c-b) = (1-(u:ℝ)/k)*b + ((u:ℝ)/k)*c := by ring
        _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left ihb (sub_nonneg.mpr hq))
          (mul_le_mul_of_nonneg_left ihc h0)).trans
            (hF.2 s u hu w hw hw' _ h0 le_rfl)

#print axioms loss_certificate
#print axioms loss_least
end
end ProjectB.TerminalLoss
