import Sharp

/-! Increasing the weight above one costs at most 1/n per unit. At every
terminal with weight at least one the score is zero. Any effect must pass
through a hit, which has already divided the weight by n. -/
namespace ProjectB.Impact
open ProjectB.Sharp

private lemma mix_shift {b c B C p z : ℝ} (hb : b ≤ B + z) (hc : c ≤ C + z)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    b + p * (max b c - b) ≤ B + p * (max B C - B) + z := by
  have hm : max b c ≤ max B C + z :=
    max_le (hb.trans (add_le_add (le_max_left _ _) le_rfl))
      (hc.trans (add_le_add (le_max_right _ _) le_rfl))
  calc
    _ = (1-p)*b + p*max b c := by ring
    _ ≤ (1-p)*(B+z) + p*(max B C + z) := add_le_add
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left hm hp)
    _ = _ := by ring

/-- One-sided unit Lipschitz bound, including weights below one. -/
theorem ordered_weights (k n s h : ℕ) (hk : 0 < k) (hn : 2 ≤ n) (hh : h ≤ k)
    (v w : ℝ) (hv : v ≤ w) :
    value k n s h v ≤ value k n s h w + (w-v) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  induction s generalizing h v w with
  | zero =>
    rw [value, value]
    let c := if h = 0 then (1:ℝ)/n else 1
    have hc : 0 ≤ c := by unfold c; split <;> positivity
    have hc' : c ≤ 1 := by
      unfold c
      split
      · exact (div_le_one (by positivity)).mpr hn'
      · exact le_rfl
    have hm : max (1-v) 0 ≤ max (1-w) 0 + (w-v) :=
      max_le (by linarith [le_max_left (1-w) 0]) (by linarith [le_max_right (1-w) 0])
    calc
      _ ≤ (max (1-w) 0 + (w-v)) * c := mul_le_mul_of_nonneg_right hm hc
      _ = max (1-w) 0 * c + (w-v)*c := add_mul _ _ _
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (sub_nonneg.mpr hv) hc')
  | succ s ih =>
    rw [value, value]
    apply mix_shift (ih h hh v w hv) _ (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hh))
    refine (ih (h-1) (by omega) (v/n) (w/n)
      (div_le_div_of_nonneg_right hv (by positivity))).trans ?_
    rw [← sub_div]
    exact add_le_add le_rfl (div_le_self (sub_nonneg.mpr hv) hn')

theorem high_weight (k n s h : ℕ) (hk : 0 < k) (hn : 2 ≤ n) (hh : h ≤ k)
    (w : ℝ) (hw : 1 ≤ w) :
    value k n s h 1 ≤ value k n s h w + (w-1)/n := by
  induction s generalizing h with
  | zero =>
    rw [value, value, sub_self, max_self, zero_mul,
      max_eq_right (sub_nonpos.mpr hw), zero_mul, zero_add]
    exact div_nonneg (sub_nonneg.mpr hw) (by positivity)
  | succ s ih =>
    rw [value, value]
    apply mix_shift (ih h hh) _ (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hh))
    rw [sub_div]
    exact ordered_weights k n s (h-1) hk hn (by omega) (1/n) (w/n)
      (div_le_div_of_nonneg_right hw (by positivity))

#print axioms ordered_weights
#print axioms high_weight
end ProjectB.Impact
