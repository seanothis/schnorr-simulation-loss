import Sharp

/-! The two weights that suffice for a single external hash, up to weight one. -/
namespace ProjectB.Impact
open ProjectB.Sharp

/-- The line through the pivot and weight one
lower-bounds the value. The inequality suffices for comparing certificates. -/
private theorem interpolate (k n s : ℕ) (hk : 0 < k) (hn : 2 ≤ n) (w : ℝ) :
    1-w + (((n:ℝ)+1)*w-n) * value k n s 1 1 ≤ value k n s 1 w := by
  let a := ((n:ℝ)+1)*w-n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hn1)
  have hp : (1:ℝ) / k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  induction s with
  | zero =>
    simp [value]
  | succ s ih =>
    have hv : 1-w + a * value k n s 0 (1/n) ≤ value k n s 0 (w/n) := by
      rw [value_empty, value_empty, max_eq_left hc]
      calc
        _ = (1-w/n) * (1/n) := by unfold a; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hmax : 1-w + a * max (value k n s 1 1) (value k n s 0 (1/n)) ≤
        max (value k n s 1 w) (value k n s 0 (w/n)) := by
      rcases le_total (value k n s 1 1) (value k n s 0 (1/n)) with h|h
      · rw [max_eq_right h]
        exact hv.trans (le_max_right _ _)
      · rw [max_eq_left h]
        exact ih.trans (le_max_left _ _)
    have hm := add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp))
      (mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 1/(k:ℝ)))
    rw [value, value, Nat.sub_self, Nat.cast_one]
    dsimp only [a] at hm
    convert hm using 1 <;> ring

theorem pivot (k n s : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    (x - value k n s 1 ((n:ℝ)/(n+1))) / ((n:ℝ)/(n+1)) = x - (1-x)/n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [balance k n s hn]
  field_simp
  ring

theorem one_weight (k n s : ℕ) (hk : 0 < k) (hn : 2 ≤ n) (x w : ℝ) (hx : x ≤ 1)
    (hw : 0 < w) (hw' : w ≤ 1) :
    (x - value k n s 1 w) / w ≤ max (x - value k n s 1 1) (x - (1-x)/n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let a := ((n:ℝ)+1)*w-n
  let b := x - value k n s 1 1
  let c := x - (1-x)/(n:ℝ)
  rw [div_le_iff₀ hw]
  rcases le_total a 0 with ha|ha
  · have hs : 1-w ≤ value k n s 1 w := by
      have h := value_stop k n s 1 w
      rw [ite_eq_right (by decide : (1:ℕ) ≠ 0), mul_one] at h
      exact (le_max_left _ _).trans h
    calc
      _ ≤ x - (1-w) := by linarith
      _ ≤ c*w := by
        have hprod := mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hx)
        dsimp only [a] at hprod
        dsimp only [c]
        field_simp
        linarith only [hprod]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right b c) hw.le
  · have hv := interpolate k n s hk hn w
    calc
      _ ≤ x - (1-w + a * value k n s 1 1) := by dsimp only [a]; linarith
      _ = a*b + ((n:ℝ)*(1-w))*c := by
        dsimp only [a,b,c]
        field_simp
        ring
      _ ≤ a * max b c + ((n:ℝ)*(1-w)) * max b c := by
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left b c) ha)
          (mul_le_mul_of_nonneg_left (le_max_right b c) (mul_nonneg hn0.le (sub_nonneg.mpr hw')))
      _ = max b c * w := by dsimp only [a]; ring

#print axioms one_weight
#print axioms pivot
end ProjectB.Impact
