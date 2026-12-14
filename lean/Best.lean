import Fork
import One

/-! Best numerical guarantee obtained by choosing a positive weight.
All comparison functions here use the definitions of the submitted module. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
open scoped ENNReal
namespace ProjectB.Impact
open ProjectB.Sharp
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

omit [DecidableEq M] in
theorem one_exact (A : Caller C M) (s : ℕ) :
    certified C A s 1 ((n:ℝ)/(n+1)) = max (base C A s 1)
      (ENNReal.ofReal (strong C A - (1-strong C A)/n)) := by
  unfold certified
  rw [pivot _ _ _ (Fact.out : n.Prime).two_le]
  rfl

theorem one_best (A : Caller C M) (s : ℕ) (w : ℝ) (hw : 0 < w) :
    forkScore n 1 (certified C A s 1 w) ≤
      forkScore n 1 (certified C A s 1 ((n:ℝ)/(n+1))) := by
  rw [one_exact]
  rcases le_total w 1 with hw1|hw1
  · apply fork_mono
    apply max_le (le_max_left _ _)
    have hc := ENNReal.ofReal_le_ofReal (one_weight _ n s
      (Fintype.card_pos (α := EvenNonce C)) (Fact.out : n.Prime).two_le
      (strong C A) w (strong_le C A) hw hw1)
    rw [ENNReal.ofReal_max, ← base_real] at hc
    exact hc
  · rw [large_equal C A s 1 Fintype.card_pos w hw1]
    exact fork_mono _ _ (le_max_left _ _)

/-- Pair the exact left-hand side of weighted_reduction with the ordinary
left-hand side. Every positive weight gives the same result outside h=1. -/
theorem no_gain (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) (hne : h ≠ 1) (w : ℝ) (hw : 0 < w) :
    let a := certified C A s h w
    let b := base C A s h
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod n)) =
      b * (b / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod n)) := by
  simp only [FiatShamir.challengeSpaceInv, ZMod.card]
  by_cases hz : h = 0
  · subst h
    rw [zero_equal C A s hq w hw]
  · exact many_equal C A s h hh (by omega) w hw

def choiceWeight (n h : ℕ) : ℝ := if h = 1 then (n:ℝ)/(n+1) else 1

/-- Selection of the optimiser depends only on n and h. -/
theorem best_weight (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    IsGreatest {z : ℝ≥0∞ | ∃ w : ℝ, 0 < w ∧ forkScore n h (certified C A s h w) = z}
      (forkScore n h (certified C A s h (choiceWeight n h))) := by
  have hn := (Fact.out : n.Prime).pos
  have hp : 0 < choiceWeight n h := by unfold choiceWeight; split <;> positivity
  refine ⟨⟨_, hp, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  by_cases he : h = 1
  · subst h
    simpa [choiceWeight] using one_best C A s w hw
  · have aux (v : ℝ) (hv : 0 < v) :
        forkScore n h (certified C A s h v) = forkScore n h (base C A s h) := by
      simpa only [forkScore, FiatShamir.challengeSpaceInv, ZMod.card] using
        no_gain C A s h hq hh he v hv
    exact (aux w hw).le.trans (aux _ hp).ge

#print axioms one_exact
#print axioms one_best
#print axioms no_gain
#print axioms best_weight
end
end ProjectB.Impact
