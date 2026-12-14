import Best

/-! Exact boundary for a one-hash improvement in the composed numerical bound.
Both clipping operations are retained throughout. -/
open Taproot Taproot.BIP340Security
open scoped ENNReal
namespace ProjectB.Audit
open ProjectB.Sharp ProjectB.Impact ProjectB.TerminalLoss
noncomputable section

private theorem score_rises (n : ℕ) (b c : ℝ≥0∞) (hc : c ≠ ⊤) :
    forkScore n 1 b < forkScore n 1 (max b c) ↔
      b < c ∧ (n:ℝ≥0∞)⁻¹ < c/(1+1) := by
  by_cases h : b < c
  · rw [max_eq_right h.le, and_iff_right h]
    unfold forkScore
    rw [Nat.cast_one]
    constructor
    · intro hi
      by_contra! hle
      rw [tsub_eq_zero_of_le hle, mul_zero] at hi
      exact (not_lt_of_ge bot_le) hi
    · intro hg
      have fin : c/(1+1) - (n:ℝ≥0∞)⁻¹ ≠ ⊤ :=
        ne_top_of_le_ne_top (by finiteness : c/(1+1) ≠ ⊤) tsub_le_self
      exact lt_of_le_of_lt (by gcongr)
        (ENNReal.mul_lt_mul_left (tsub_pos_of_lt hg).ne' fin h)
  · simp [max_eq_left (le_of_not_gt h), h]

/-- With one public hash the pivot must both beat the additive input and
clear the zero region of the fork. Equality at either boundary gives no gain. -/
theorem threshold (n : ℕ) (hn : 0 < n) (x L : ℝ) :
    forkScore n 1 (ENNReal.ofReal (x-L)) <
      forkScore n 1 (max (ENNReal.ofReal (x-L)) (ENNReal.ofReal (x-(1-x)/n))) ↔
    max (1-(n:ℝ)*L) (3/((n:ℝ)+1)) < x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have cut : (n:ℝ≥0∞)⁻¹ < ENNReal.ofReal (x-(1-x)/n)/(1+1) ↔
      3/((n:ℝ)+1) < x := by
    rw [show (1:ℝ≥0∞)+1 = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn',
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    field_simp
    constructor <;> intro H <;> linarith
  have beat : x-L < x-(1-x)/n ↔ 1-(n:ℝ)*L < x := by
    field_simp
    constructor <;> intro H <;> linarith
  rw [score_rises n _ _ ENNReal.ofReal_ne_top, cut, max_lt_iff, ← beat]
  by_cases h : 3/((n:ℝ)+1) < x
  · have hp : 0 < x-(1-x)/n := by
      rw [div_lt_iff₀ (by positivity)] at h
      rw [sub_pos, div_lt_iff₀ hn']
      linarith
    rw [ENNReal.ofReal_lt_ofReal_iff hp]
  · simp [h]

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

/-- Numerical comparison for the actual typed score functions. The branchwise
query bounds are needed when using these expressions as guarantees. -/
theorem typed_threshold (A : Caller C M) (s : ℕ) :
    forkScore n 1 (base C A s 1) <
      forkScore n 1 (certified C A s 1 ((n:ℝ)/(n+1))) ↔
    max (1-(n:ℝ)*loss (Fintype.card (EvenNonce C)) n s 1 1)
      (3/((n:ℝ)+1)) < strong C A := by
  rw [one_exact, base_real, value_eq_loss _ _ _ _ (Fact.out : n.Prime).two_le
    1 zero_le_one le_rfl]
  exact threshold n (Fact.out : n.Prime).pos _ _

#print axioms threshold
#print axioms typed_threshold
end
end ProjectB.Audit
