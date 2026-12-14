import High
import Low

/-! Compare the numerical lower bounds in the stated VCVio reduction.
This is an equality about the lower bounds, not a sharpness theorem for
the reduction's actual success probability. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
open scoped ENNReal
namespace ProjectB.Impact
open ProjectB.Sharp ProjectB.TerminalLoss
noncomputable section

/-- The nonnegative part is implemented by subtraction in ENNReal. -/
def forkScore (n h : ℕ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  a * (a / ((h:ℝ≥0∞)+1) - (n:ℝ≥0∞)⁻¹)

theorem fork_mono (n h : ℕ) {a b : ℝ≥0∞} (hab : a ≤ b) :
    forkScore n h a ≤ forkScore n h b := by
  unfold forkScore
  gcongr

theorem plateau (n h : ℕ) {a b : ℝ≥0∞} (hab : a ≤ max b (n:ℝ≥0∞)⁻¹) :
    forkScore n h a ≤ forkScore n h b := by
  rcases le_max_iff.mp hab with h₁ | h₂
  · exact fork_mono n h h₁
  · have ha : a / ((h:ℝ≥0∞)+1) ≤ (n:ℝ≥0∞)⁻¹ := by
      exact (ENNReal.div_le_iff (by positivity) (by finiteness)).mpr
        (h₂.trans (le_mul_of_one_le_right (by positivity) (by simp)))
    unfold forkScore
    rw [tsub_eq_zero_of_le ha, mul_zero]
    exact bot_le

theorem large_ratio (k n s h : ℕ) (hk : 0 < k) (hn : 2 ≤ n) (hh : h ≤ k)
    (x w : ℝ) (hw : 1 ≤ w) :
    (x - value k n s h w)/w ≤ max (x - value k n s h 1) (1/(n:ℝ)) := by
  let z := max (x - value k n s h 1) (1/(n:ℝ))
  have a : x - value k n s h 1 ≤ z := le_max_left _ _
  have b : 1/(n:ℝ) ≤ z := le_max_right _ _
  have c := high_weight k n s h hk hn hh w hw
  rw [div_le_iff₀ (by linarith : 0 < w)]
  change x - value k n s h w ≤ z*w
  have d := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hw)
  rw [← mul_div_assoc, mul_one] at d
  linarith only [a,c,d]

theorem small_ratio (k n s h : ℕ) (hn : 2 ≤ n) (hh : 2 ≤ h)
    (x w : ℝ) (hx : x ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1) :
    (x - value k n s h w)/w ≤ x - value k n s h 1 := by
  rw [div_le_iff₀ hw, affine k n s h hn hh w hw.le hw1]
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hw1)]

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

/-- Same subtraction as memo_win_reduction. -/
def base (A : Caller C M) (s h : ℕ) : ℝ≥0∞ :=
  SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A - winPenalty C s h

theorem base_real (A : Caller C M) (s h : ℕ) :
    base C A s h = ENNReal.ofReal
      (strong C A - value (Fintype.card (EvenNonce C)) n s h 1) := by
  rw [value_eq_loss _ _ _ _ (Fact.out : n.Prime).two_le 1 zero_le_one le_rfl]
  have hL : 0 ≤ loss (Fintype.card (EvenNonce C)) n s h 1 := by
    simpa using initial_le (Fintype.card (EvenNonce C)) n s h 1
  have hfin : SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A ≠ ⊤ := by
    rw [left_keys]
    exact prEvent_ne_top _
  unfold base winPenalty strong
  rw [ENNReal.ofReal_sub _ hL, ENNReal.ofReal_toReal hfin]

theorem large_equal (A : Caller C M) (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C))
    (w : ℝ) (hw : 1 ≤ w) :
    forkScore n h (certified C A s h w) = forkScore n h (base C A s h) := by
  apply le_antisymm _ (fork_mono _ _ (le_max_left _ _))
  apply plateau
  apply max_le (le_max_left _ _)
  have bound := ENNReal.ofReal_le_ofReal (large_ratio _ n s h Fintype.card_pos
    (Fact.out : n.Prime).two_le hh (strong C A) w hw)
  have hn : (0:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).pos
  rw [ENNReal.ofReal_max, ← base_real, one_div, ENNReal.ofReal_inv_of_pos hn,
    ENNReal.ofReal_natCast] at bound
  exact bound

theorem small_equal (A : Caller C M) (s h : ℕ) (hh : 2 ≤ h)
    (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) :
    certified C A s h w = base C A s h := by
  change max (base C A s h) _ = _
  apply max_eq_left
  rw [base_real]
  exact ENNReal.ofReal_le_ofReal (small_ratio _ n s h (Fact.out : n.Prime).two_le hh
    (strong C A) w (strong_le C A) hw hw1)

/-- No positive weight improves the composed bound when h ≥ 2. -/
theorem many_equal (A : Caller C M) (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C))
    (h2 : 2 ≤ h) (w : ℝ) (hw : 0 < w) :
    forkScore n h (certified C A s h w) = forkScore n h (base C A s h) := by
  rcases le_total w 1 with hw1|hw1
  · rw [small_equal C A s h h2 w hw hw1]
  · exact large_equal C A s h hh w hw1

theorem zero_equal (A : Caller C M) (s : ℕ) (hq : Bounded C A s 0)
    (w : ℝ) (hw : 0 < w) : certified C A s 0 w = base C A s 0 := by
  change max (base C A s 0) _ = _
  apply max_eq_left
  rw [base_real]
  apply ENNReal.ofReal_le_ofReal
  have hx := support_bound C A s 0 hq (Nat.zero_le _) 0 le_rfl
  rw [value_empty, sub_zero, max_eq_left zero_le_one, one_mul, zero_mul, sub_zero] at hx
  rw [value_empty, value_empty, sub_self, max_self, zero_mul, sub_zero, div_le_iff₀ hw]
  rcases le_total w 1 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, sub_zero]
    exact le_mul_of_one_le_right ENNReal.toReal_nonneg h

#print axioms fork_mono
#print axioms plateau
#print axioms large_ratio
#print axioms small_ratio
#print axioms base_real
#print axioms large_equal
#print axioms small_equal
#print axioms many_equal
#print axioms zero_equal
end
end ProjectB.Impact
