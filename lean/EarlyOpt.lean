import ScorePlus
import ScoreReview

/-! The weight choice controls the input up to 1/n. This suffices for any
monotone score constant on the initial interval, in particular the score G.
The statements optimise a numerical certificate, not the solver's success.
The query bounds are required separately when certifying that success. -/

open Taproot Taproot.BIP340Security
open scoped ENNReal
namespace ProjectB.Early
open ProjectB.Sharp ProjectB.Impact ProjectB.TerminalLoss

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

private theorem certified_real (A : Caller C M) (s h : ℕ) (w : ℝ) :
    (certified C A s h w).toReal =
      max (base C A s h).toReal
        (max ((strong C A - value (Fintype.card (EvenNonce C)) n s h w) / w) 0) := by
  change (max (base C A s h) _).toReal = _
  rw [base_real, ENNReal.toReal_max ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal' (r := (_ / w))]

/-- Every positive weight gives at most the chosen certificate or 1/n.
The possible excess below 1/n is why the plateau of the score matters. -/
theorem certificate_envelope (A : Caller C M) (s h : ℕ)
    (hp : 0 < h) (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 < w) :
    (certified C A s h w).toReal ≤
      max (certified C A s h (choiceWeight n h)).toReal (1/(n:ℝ)) := by
  have hb : (base C A s h).toReal ≤ (certified C A s h (choiceWeight n h)).toReal := by
    rw [certified_real]
    exact le_max_left _ _
  rcases le_total w 1 with hw1|hw1
  · apply le_max_of_le_left
    by_cases he : h = 1
    · subst h
      rw [certified_real, choiceWeight, ite_eq_left rfl, one_exact, base_real,
        ENNReal.toReal_max ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      refine max_le (le_max_left _ _) (max_le ?_ ?_)
      · exact (one_weight _ n s (Fintype.card_pos (α := EvenNonce C))
          (Fact.out : n.Prime).two_le (strong C A) w (strong_le C A) hw hw1).trans
          (max_le_max (le_max_left _ _) (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [small_equal C A s h (by omega) w hw hw1]
      exact hb
  · rw [certified_real]
    refine max_le (hb.trans (le_max_left _ _)) (max_le ?_ ?_)
    · have hbase : strong C A - value (Fintype.card (EvenNonce C)) n s h 1 ≤
          (base C A s h).toReal := by
        rw [base_real, ENNReal.toReal_ofReal']
        exact le_max_left _ _
      exact (large_ratio _ n s h Fintype.card_pos (Fact.out : n.Prime).two_le
        hh (strong C A) w hw1).trans (max_le_max (hbase.trans hb) le_rfl)
    · exact le_max_of_le_left ENNReal.toReal_nonneg

/-- A sufficient condition for the prescribed positive weight to optimise
the given scalar objective. -/
theorem optimal_of_plateau (A : Caller C M) (s h : ℕ)
    (hp : 0 < h) (hh : h ≤ Fintype.card (EvenNonce C))
    (Φ : ℝ → ℝ) (hm : Monotone Φ) (hz : Φ (1/(n:ℝ)) ≤ Φ 0) :
    IsGreatest {z : ℝ | ∃ w : ℝ, 0 < w ∧ Φ (certified C A s h w).toReal = z}
      (Φ (certified C A s h (choiceWeight n h)).toReal) := by
  have hn := (Fact.out : n.Prime).pos
  have hpos : 0 < choiceWeight n h := by unfold choiceWeight; split <;> positivity
  refine ⟨⟨_, hpos, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rcases le_max_iff.mp (certificate_envelope C A s h hp hh w hw) with a|a
  · exact hm a
  · exact (hm a).trans (hz.trans (hm ENNReal.toReal_nonneg))

/-- The earlier-slot objective is maximised at the same weight as the conventional score. -/
theorem best_weight (A : Caller C M) (s h : ℕ)
    (hp : 0 < h) (hh : h ≤ Fintype.card (EvenNonce C)) :
    IsGreatest {z : ℝ | ∃ w : ℝ, 0 < w ∧ ScoreReview.G n h (certified C A s h w).toReal = z}
      (ScoreReview.G n h (certified C A s h (choiceWeight n h)).toReal) := by
  have hn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  have hh0 : (0:ℝ) < h := by exact_mod_cast hp
  apply optimal_of_plateau C A s h hp hh _ (fun _ _ => ScoreReview.G_mono hn hh0)
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hv : ScoreReview.v n (1/(n:ℝ)) = 0 := by
    unfold ScoreReview.v
    rw [one_div, mul_inv_cancel₀ hn0, sub_self, zero_div, max_self]
  unfold ScoreReview.G
  rw [hv, zero_mul]
  exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

/-- Beyond one hash every positive weight gives the same earlier-slot certificate. -/
theorem many_equal (A : Caller C M) (s h : ℕ)
    (hp : 2 ≤ h) (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 < w) :
    ScoreReview.G n h (certified C A s h w).toReal =
      ScoreReview.G n h (base C A s h).toReal := by
  have hn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  have hh0 : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  apply le_antisymm
  · have hs := (ProjectB.Early.best_weight C A s h (by omega) hh).2 ⟨w,hw,rfl⟩
    rw [show choiceWeight n h = 1 by unfold choiceWeight; exact ite_eq_right (by omega),
        small_equal C A s h hp 1 zero_lt_one le_rfl] at hs
    exact hs
  · apply ScoreReview.G_mono hn hh0
    rw [certified_real]
    exact le_max_left _ _

/-- Exact strict-gain condition for the actual typed inputs of the earlier-slot score. -/
theorem typed_threshold (A : Caller C M) (s : ℕ) :
    ScoreReview.G n 1 (base C A s 1).toReal <
      ScoreReview.G n 1 (certified C A s 1 ((n:ℝ)/(n+1))).toReal ↔
    max (1-(n:ℝ)*loss (Fintype.card (EvenNonce C)) n s 1 1)
      ((3*(n:ℝ)-1)/(n*(n+1))) < strong C A := by
  have hn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  rw [one_exact, base_real, value_eq_loss _ _ _ _ (Fact.out : n.Prime).two_le
    1 zero_le_one le_rfl, ENNReal.toReal_max ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  exact ScoreReview.gain hn _ _

#print axioms certificate_envelope
#print axioms optimal_of_plateau
#print axioms best_weight
#print axioms many_equal
#print axioms typed_threshold

end ProjectB.Early
