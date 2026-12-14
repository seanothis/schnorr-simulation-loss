import Sharp
/-! An affine piece of the weighted support function. -/
namespace ProjectB.Impact
open ProjectB.Sharp
noncomputable section

private lemma scale_max (x y r : ℝ) (hr : 0 ≤ r) :
    max (1-r+r*x) (1-r+r*y) = 1-r+r*max x y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h, max_eq_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hr))]
  · rw [max_eq_left h, max_eq_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hr))]

/-- At one remaining mark this identity needs the smaller post-hit weight.
With at least two marks the full unit interval is available. -/
theorem affine_scale (k n s h : ℕ) (hn : 2 ≤ n) (hh : 1 ≤ h)
    (r w : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hp : h = 1 → w ≤ 1/(n:ℝ)) :
    value k n s h (r*w) = 1-r+r*value k n s h w := by
  have hrw : r*w ≤ w := mul_le_of_le_one_left hw hr1
  induction s generalizing h w with
  | zero =>
    rw [value, value, max_eq_left (sub_nonneg.mpr (hrw.trans hw1)),
      max_eq_left (sub_nonneg.mpr hw1), ite_eq_right (show h ≠ 0 by omega)]
    ring
  | succ s ih =>
    have keep := ih h hh w hw hw1 hp hrw
    by_cases h1 : h = 1
    · subst h
      rw [value, value, Nat.sub_self, max_eq_left (value_reserved k n s hn w hw (hp rfl)),
        max_eq_left (value_reserved k n s hn (r*w) (by positivity) (hrw.trans (hp rfl))), keep]
      ring
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hdiv : w/(n:ℝ) ≤ 1 := (div_le_self hw hn').trans hw1
    have hit := ih (h-1) (by omega) (w/n) (by positivity) hdiv
      (fun _ => div_le_div_of_nonneg_right hw1 (by positivity))
      (mul_le_of_le_one_left (by positivity) hr1)
    rw [value, value, mul_div_assoc, keep, hit, scale_max _ _ _ hr]
    ring

theorem affine (k n s h : ℕ) (hn : 2 ≤ n) (hh : 2 ≤ h)
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    value k n s h w = 1-w+w*value k n s h 1 := by
  simpa only [mul_one] using affine_scale k n s h hn (by omega)
    w 1 hw hw1 zero_le_one le_rfl (by intro; omega)

#print axioms affine_scale
#print axioms affine
end
end ProjectB.Impact
