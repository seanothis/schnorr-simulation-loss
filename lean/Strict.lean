import ClosedForm
/-! An exact comparison with TwoLabels.cost. The complete-occupancy
correction is positive precisely when all marked boxes can be visited. -/

namespace ProjectB.TerminalLoss
noncomputable section

lemma allHit_empty (k s : ℕ) : allHit k s 0 = 1 := by
  induction s with
  | zero => simp [allHit]
  | succ s ih => simp [allHit, ih]

lemma allHit_impossible (k s u : ℕ) (hu : s < u) : allHit k s u = 0 := by
  induction s generalizing u with
  | zero => simp [allHit, Nat.ne_of_gt hu]
  | succ s ih =>
    rw [allHit, ih u (by omega), ih (u-1) (by omega)]
    ring

private lemma allHit_mix (k s u : ℕ) :
    allHit k (s+1) u = (1 - (u:ℝ) / k) * allHit k s u +
      (u:ℝ) / k * allHit k s (u-1) := by
  rw [allHit]
  ring

lemma allHit_range (k s u : ℕ) (hk : u ≤ k) :
    0 ≤ allHit k s u ∧ allHit k s u ≤ 1 := by
  induction s generalizing u with
  | zero => rw [allHit]; split <;> norm_num
  | succ s ih =>
    by_cases h : u = 0
    · simp [h, allHit_empty]
    have kp : 0 < k := by omega
    have hu : 0 ≤ 1 - (u:ℝ) / k :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))
    have hq : 0 ≤ (u:ℝ)/k := by positivity
    obtain ⟨hl,hh⟩ := ih u hk
    obtain ⟨hl',hh'⟩ := ih (u-1) (by omega)
    rw [allHit_mix]
    refine ⟨add_nonneg (mul_nonneg hu hl) (mul_nonneg hq hl'), ?_⟩
    linarith [mul_le_mul_of_nonneg_left hh hu, mul_le_mul_of_nonneg_left hh' hq]

lemma allHit_positive (k s u : ℕ) (hk : u ≤ k) :
    0 < allHit k s u ↔ u ≤ s := by
  constructor
  · intro hp
    by_contra! h
    rw [allHit_impossible k s u h] at hp
    exact (lt_irrefl _ hp)
  · intro hu
    induction s generalizing u with
    | zero => simp [Nat.eq_zero_of_le_zero hu, allHit_empty]
    | succ s ih =>
      by_cases h : u = 0
      · simp [h, allHit_empty]
      have up : 0 < u := by omega
      have kp : 0 < k := by omega
      have hp : 0 ≤ 1 - (u:ℝ) / k :=
        sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))
      rw [allHit_mix]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hp (allHit_range k s u hk).1)
        (mul_pos (by positivity) (ih (u-1) (by omega) (by omega)))

lemma credit_formula (n u : ℕ) (hn : 2 ≤ n) (hu : 0 < u) :
    credit n u = ((n:ℝ) - 1) / (n:ℝ)^u := by
  have hn' : 0 < n := by omega
  cases u with
  | zero => omega
  | succ u =>
    induction u with
    | zero =>
      rw [credit, pow_one]
      field_simp
    | succ u ih =>
      rw [credit, ih (by omega), pow_succ _ (u+1)]
      field_simp

lemma credit_positive (n u : ℕ) (hn : 2 ≤ n) (hu : 0 < u) :
    0 < credit n u := by
  rw [credit_formula n u hn hu]
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (sub_pos.mpr hn') (pow_pos (by linarith) _)

/-- Uniform comparison, including the vacuous case with no hash queries. -/
theorem loss_comparison (k n s u : ℕ) (hk : 0 < k) (hn : 2 ≤ n) (hu : u ≤ k) :
    loss k n s u 1 ≤ (↑(TwoLabels.cost k n s u):ℝ) ∧
    (loss k n s u 1 < (↑(TwoLabels.cost k n s u):ℝ) ↔ 0 < u ∧ u ≤ s) := by
  by_cases hu0 : u = 0
  · subst u
    have hz : loss k n s 0 1 = 0 ∧ TwoLabels.cost k n s 0 = 0 := by
      induction s with
      | zero => simp [loss, TwoLabels.cost]
      | succ s ih => simp [loss, TwoLabels.cost, ih]
    simp [hz]
  have up : 0 < u := by omega
  let c := if u = 1 then credit n u ^ 2 else credit n u
  have hc : 0 < c := by
    have h := credit_positive n u hn up
    unfold c
    split
    · exact pow_pos h _
    · exact h
  have hg : (↑(TwoLabels.cost k n s u):ℝ) - loss k n s u 1 = c * allHit k s u := by
    by_cases h : u = 1
    · subst u
      rw [loss_one k n s hk hn, cost_one_hit k n s hk hn]
      simp only [c, ite_true, credit]
      ring
    · rw [loss_many k n s u hu hn (by omega)]
      simp [c, h]
  constructor
  · rw [← sub_nonneg, hg]
    exact mul_nonneg hc.le (allHit_range k s u hu).1
  · rw [← sub_pos, hg, mul_pos_iff_of_pos_left hc, allHit_positive k s u hu]
    simp [up]

/-- The correction for at least two hashes, with its coefficient expanded. -/
theorem loss_many_formula (k n s u : ℕ) (hk : u ≤ k) (hn : 2 ≤ n) (hu : 2 ≤ u) :
    loss k n s u 1 = (↑(TwoLabels.cost k n s u):ℝ) -
      ((n:ℝ) - 1) / (n:ℝ)^u * allHit k s u := by
  rw [loss_many k n s u hk hn hu, credit_formula n u hn (by omega)]

#print axioms loss_many_formula
#print axioms allHit_range
#print axioms allHit_positive
#print axioms credit_formula
#print axioms credit_positive
#print axioms loss_comparison
end
end ProjectB.TerminalLoss
