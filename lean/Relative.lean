import Strict

/-! Scale of the improvement when at least two hashes are allowed. -/
namespace ProjectB.TerminalLoss
noncomputable section

/-- The contribution from visiting all marks is a lower bound on the old charge. -/
theorem all_charge (k n s u : ℕ) (hk : 0 < k) (hn : 2 ≤ n) (hu : u ≤ k) :
    (1 - 1/(n:ℝ)^u) * allHit k s u ≤ (↑(TwoLabels.cost k n s u) : ℝ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn1)
  induction s generalizing u with
  | zero =>
    cases u <;> simp [allHit, TwoLabels.cost]
  | succ s ih =>
    cases u with
    | zero =>
      simp only [pow_zero, div_one, sub_self, zero_mul]
      exact_mod_cast (TwoLabels.cost_valid hk (show 0 < n by omega) (s+1) 0 hu).1
    | succ u =>
      have q : ((u+1:ℕ):ℝ)/k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hu)
      have hu' : u ≤ k := by omega
      have hh : (1 - 1/(n:ℝ)^(u+1)) * allHit k s u ≤
          1 - 1/(n:ℝ) + (↑(TwoLabels.cost k n s u):ℝ)/n := by
        calc
          _ = (1 - 1/(n:ℝ)) * allHit k s u +
              ((1 - 1/(n:ℝ)^u)*allHit k s u)/n := by
            rw [pow_succ]
            ring
          _ ≤ _ := add_le_add (mul_le_of_le_one_right he (allHit_range k s u hu').2)
            (div_le_div_of_nonneg_right (ih u hu') (by positivity))
      have h := add_le_add (mul_le_mul_of_nonneg_left (ih (u+1) hu) (sub_nonneg.mpr q))
        (mul_le_mul_of_nonneg_left hh (show 0 ≤ ((u+1:ℕ):ℝ)/k by positivity))
      rw [TwoLabels.cost, allHit, Nat.add_sub_cancel]
      unfold TwoLabels.hitCost
      push_cast at h ⊢
      convert h using 1 <;> ring

/-- A relative statement without dividing by the old penalty, which can vanish. -/
theorem relative_saving (k n s u : ℕ) (hn : 2 ≤ n) (hu : 2 ≤ u) (hk : u ≤ k) :
    ((n:ℝ)^u - 1) * ((↑(TwoLabels.cost k n s u):ℝ) - loss k n s u 1) ≤
      ((n:ℝ) - 1) * (↑(TwoLabels.cost k n s u):ℝ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [loss_many_formula k n s u hk hn hu, sub_sub_cancel]
  calc
    _ = ((n:ℝ) - 1) * ((1 - 1/(n:ℝ)^u) * allHit k s u) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (all_charge k n s u (by omega) hn hk)
      (sub_nonneg.mpr hn1)

#print axioms all_charge
#print axioms relative_saving
end
end ProjectB.TerminalLoss
