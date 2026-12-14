import EarlyOpt

/-! Compare the earlier-slot score to the actual extended-nonnegative
expression in the pinned reduction, including the same uniform fallback on
both sides. The conversion retains the positive part at the zero plateau. -/

open scoped ENNReal
namespace ProjectB.Early
open ProjectB.Impact

private theorem clipped_sub {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a - b).toReal = max (a.toReal - b.toReal) 0 := by
  rcases le_total b a with h|h
  · rw [ENNReal.toReal_sub_of_le h ha, max_eq_left (sub_nonneg.mpr (ENNReal.toReal_mono ha h))]
  · rw [tsub_eq_zero_of_le h, ENNReal.toReal_zero,
      max_eq_right (sub_nonpos.mpr (ENNReal.toReal_mono hb h))]

/-- The conventional VCVio score written using real arithmetic. -/
theorem fork_real {n : ℕ} (hn : 0 < n) (h : ℕ) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (forkScore n h a).toReal = ScoreReview.F n h a.toReal := by
  unfold forkScore ScoreReview.F
  rw [ENNReal.toReal_mul, clipped_sub (ENNReal.div_ne_top ha (by positivity))
      (ENNReal.inv_ne_top.mpr (by positivity)),
    ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_one,
    one_div]

/-- Comparing scores at the same finite input, before fallback. -/
theorem fork_comparison {n h : ℕ} (hn : 1 < n) (hh : 0 < h)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    (forkScore n h a).toReal ≤ ScoreReview.G n h a.toReal ∧
      ((forkScore n h a).toReal < ScoreReview.G n h a.toReal ↔
        ScoreReview.cut n h < a.toReal) := by
  rw [fork_real (by omega : 0 < n) h ha]
  exact ScoreReview.comparison (by exact_mod_cast hn) (by exact_mod_cast hh)

/-- The affine correction preserves the full strict-improvement region. -/
theorem fork_comparison_plus {n h : ℕ} (hn : 1 < n) (hh : 0 < h)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    let old := 1/(n:ℝ) + (1-1/(n:ℝ)) * (forkScore n h a).toReal
    let new := 1/(n:ℝ) + (1-1/(n:ℝ)) * ScoreReview.G n h a.toReal
    old ≤ new ∧ (old < new ↔ ScoreReview.cut n h < a.toReal) := by
  obtain ⟨le,lt⟩ := fork_comparison hn hh ha
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have cpos : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hn')
  dsimp only
  rw [add_le_add_iff_left, add_lt_add_iff_left, mul_lt_mul_iff_right₀ cpos]
  exact ⟨mul_le_mul_of_nonneg_left le cpos.le, lt⟩

#print axioms fork_real
#print axioms fork_comparison
#print axioms fork_comparison_plus

end ProjectB.Early
