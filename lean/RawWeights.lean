import Best

/-! Raw positive weights versus the comparison that also retains weight one.
Only the numerical guarantees from the specified fork are optimised here. -/
open Taproot Taproot.BIP340Security
open scoped ENNReal
namespace ProjectB.Audit
open ProjectB.Sharp ProjectB.Impact
noncomputable section

/-- Raw single-weight score. No comparison to the additive certificate. -/
def raw (k n s h : ℕ) (x w : ℝ) : ℝ≥0∞ :=
  forkScore n h (ENNReal.ofReal ((x - value k n s h w)/w))

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

abbrev scoreOf (A : Caller C M) (s h : ℕ) :=
  raw (Fintype.card (EvenNonce C)) n s h (strong C A)

/-- The certified score evaluates the better of two raw weights. -/
theorem certified_pair (A : Caller C M) (s h : ℕ) (w : ℝ) :
    forkScore n h (certified C A s h w) =
    max (scoreOf C A s h 1) (scoreOf C A s h w) := by
  let z := ENNReal.ofReal ((strong C A - value (Fintype.card (EvenNonce C)) n s h w)/w)
  have he : scoreOf C A s h 1 = forkScore n h (base C A s h) := by
    rw [base_real, scoreOf, raw, div_one]
  rw [he]
  change forkScore n h (max (base C A s h) z) = max _ (forkScore n h z)
  rcases le_total (base C A s h) z with hle | hle
  · rw [max_eq_right hle, max_eq_right (fork_mono n h hle)]
  · rw [max_eq_left hle, max_eq_left (fork_mono n h hle)]

/-- For h = 1 compare 1 and n/(n+1). For h ≠ 1 weight one alone suffices.
Other weights need not attain this maximum without the additive fallback. -/
theorem raw_maximum (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    IsGreatest {z : ℝ≥0∞ | ∃ w : ℝ, 0 < w ∧ scoreOf C A s h w = z}
      (if h = 1 then max (scoreOf C A s h 1) (scoreOf C A s h ((n:ℝ)/(n+1)))
       else scoreOf C A s h 1) := by
  have hn := (Fact.out : n.Prime).pos
  have hp : 0 < choiceWeight n h := by unfold choiceWeight; split <;> positivity
  have opt := best_weight C A s h hq hh
  rw [certified_pair] at opt
  suffices IsGreatest {z : ℝ≥0∞ | ∃ w : ℝ, 0 < w ∧ scoreOf C A s h w = z}
      (max (scoreOf C A s h 1) (scoreOf C A s h (choiceWeight n h))) by
    by_cases he : h = 1 <;> simpa [he, choiceWeight] using this
  constructor
  · rcases le_total (scoreOf C A s h 1) (scoreOf C A s h (choiceWeight n h)) with a|a
    · exact ⟨_, hp, (max_eq_right a).symm⟩
    · exact ⟨1, zero_lt_one, (max_eq_left a).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    have le := opt.2 (show forkScore n h (certified C A s h w) ∈
      {z : ℝ≥0∞ | ∃ v : ℝ, 0 < v ∧ forkScore n h (certified C A s h v) = z}
      from ⟨w,hw,rfl⟩)
    rw [certified_pair] at le
    exact (le_max_right _ _).trans le

private theorem scalar_score (x : ℝ) (hx : 0 ≤ x) :
    forkScore 5 1 (ENNReal.ofReal x) = ENNReal.ofReal (x * (x/2 - 1/5)) := by
  unfold forkScore
  rw [ENNReal.ofReal_mul hx, ENNReal.ofReal_sub _ (by norm_num : (0:ℝ) ≤ 1/5),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 5)]
  norm_num

/-- Scalar regressions only. These inputs are not claims of game realisability. -/
theorem pivot_alone_can_lose :
    raw 2 5 1 1 (1/2) (5/6) < raw 2 5 1 1 (1/2) 1 := by
  have a : ((1/2:ℝ) - value 2 5 1 1 (5/6))/(5/6) = 2/5 := by norm_num [value, max_def]
  have b : ((1/2:ℝ) - value 2 5 1 1 1)/1 = 21/50 := by norm_num [value, max_def]
  rw [raw, raw, a, b, scalar_score _ (by norm_num), scalar_score _ (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

theorem pivot_alone_can_win :
    raw 2 5 1 1 (4/5) 1 < raw 2 5 1 1 (4/5) (5/6) := by
  have a : ((4/5:ℝ) - value 2 5 1 1 (5/6))/(5/6) = 19/25 := by norm_num [value, max_def]
  have b : ((4/5:ℝ) - value 2 5 1 1 1)/1 = 18/25 := by norm_num [value, max_def]
  rw [raw, raw, a, b, scalar_score _ (by norm_num), scalar_score _ (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

#print axioms certified_pair
#print axioms raw_maximum
#print axioms pivot_alone_can_lose
#print axioms pivot_alone_can_win
end
end ProjectB.Audit
