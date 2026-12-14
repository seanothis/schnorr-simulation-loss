import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Scalar check for the probability scores on manuscript pages 12-15.
   This file has no hypothesis that any particular experiment meets a score.
   The earlier-slot probability argument is separate. -/
namespace ScoreReview
noncomputable section

def v (n y : ℝ) := max ((n*y-1)/(n-1)) 0
def F (n h y : ℝ) := y * max (y/(h+1) - 1/n) 0
def G (n h y : ℝ) := v n y * max (v n y/h - 1/n) 0
def cut (n h : ℝ) := (h+1)/n - h/n^2

variable {n h y : ℝ}

theorem cut_pos (hn : 1 < n) (hh : 0 < h) : 0 < cut n h := by
  have hn0 : 0 < n := by linarith
  unfold cut
  field_simp
  nlinarith

theorem passes (hn : 1 < n) (hh : 0 < h) :
    1 / n < v n y / h ↔ cut n h < y := by
  have hn0 : 0 < n := by linarith
  have hnm : 0 < n-1 := by linarith
  rw [lt_div_iff₀ hh]
  unfold v cut
  rw [lt_max_iff, or_iff_left (not_lt.mpr (by positivity)), lt_div_iff₀ hnm]
  field_simp
  constructor <;> intro H <;> linarith

theorem positive (hn : 1 < n) (hh : 0 < h) :
    0 < G n h y ↔ cut n h < y := by
  rw [← passes hn hh]
  unfold G
  constructor
  · intro l
    by_contra! hle
    rw [max_eq_right (sub_nonpos.mpr hle), mul_zero] at l
    exact (lt_irrefl _) l
  · intro hlt
    have hn0 : 0 < n := by linarith
    have hv : 0 < v n y := lt_trans (by positivity) ((lt_div_iff₀ hh).mp hlt)
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    exact mul_pos hv (sub_pos.mpr hlt)

private lemma factors (hn : 1 < n) (hh : 0 < h) (hy : (h+1)/n ≤ y) :
    y/(h+1) < v n y /h ∧ y-(h+1)/n < v n y-h/n := by
  have hn0 : 0 < n := by linarith
  have hnm : 0 < n-1 := by linarith
  have h1 : 0 < h+1 := by linarith
  have ha := (div_le_iff₀ hn0).mp hy
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hnz : 0 < n*y-1 := by linarith
  unfold v
  rw [max_eq_left (div_pos hnz hnm).le]
  constructor
  · rw [div_lt_div_iff₀ h1 hh, div_mul_eq_mul_div, lt_div_iff₀ hnm]
    nlinarith only [ha, mul_pos hp hh]
  · field_simp
    nlinarith only [hnz]

theorem strict_above (hn : 1 < n) (hh : 0 < h) (hy : (h+1)/n ≤ y) :
    F n h y < G n h y := by
  obtain ⟨hl,hr⟩ := factors hn hh hy
  have hn0 : 0 < n := by linarith
  have h1 : 0 < h+1 := by linarith
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hle : 1/n ≤ y/(h+1) := by
    rw [le_div_iff₀ h1]
    simpa only [div_mul_eq_mul_div, one_mul] using hy
  unfold F G
  rw [max_eq_left (sub_nonneg.mpr hle),max_eq_left (sub_nonneg.mpr (hle.trans hl.le))]
  calc
    _ = y/(h+1) * (y-(h+1)/n) := by field_simp
    _ < y/(h+1) * (v n y-h/n) := mul_lt_mul_of_pos_left hr (div_pos hp h1)
    _ ≤ v n y/h * (v n y-h/n) :=
      mul_le_mul_of_nonneg_right hl.le ((sub_nonneg.mpr hy).trans hr.le)
    _ = _ := by field_simp

theorem comparison (hn : 1 < n) (hh : 0 < h) :
    F n h y ≤ G n h y ∧ (F n h y < G n h y ↔ cut n h < y) := by
  rcases le_total ((h+1)/n) y with hy|hy
  · have hs := strict_above hn hh hy
    refine ⟨hs.le, iff_of_true hs ?_⟩
    have hn0 : 0 < n := by linarith
    exact lt_of_lt_of_le (sub_lt_self _ (by positivity : 0 < h/n^2)) hy
  · have hn0 : 0 < n := by linarith
    have hle : y/(h+1) ≤ 1/n := by
      rw [div_le_iff₀ (by positivity : 0<h+1)]
      simpa only [div_mul_eq_mul_div, one_mul] using hy
    have he : F n h y = 0 := by
      unfold F
      rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
    rw [he]
    exact ⟨mul_nonneg (le_max_right _ _) (le_max_right _ _), positive hn hh⟩

private lemma subtract_same {a b : ℝ} (h : a ≤ b) (c : ℝ) : a - c ≤ b - c := by linarith

theorem v_mono (hn : 1 < n) {a b : ℝ} (hab : a ≤ b) : v n a ≤ v n b :=
  max_le_max (div_le_div_of_nonneg_right
    (subtract_same (mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ n)) 1)
      (by linarith : 0 ≤ n - 1)) le_rfl

theorem G_mono (hn : 1 < n) (hh : 0 < h) {a b : ℝ} (hab : a ≤ b) :
    G n h a ≤ G n h b := by
  have hv := v_mono hn hab
  exact mul_le_mul hv (max_le_max
    (subtract_same (div_le_div_of_nonneg_right hv hh.le) _) le_rfl)
    (le_max_right _ _) (le_max_right _ _)

/-- The correct clipped form of the comparison from q to v. -/
theorem clipped_step (hh : 0 < h) {q mass : ℝ}
    (hq : v n y ≤ q) (hm : 0 ≤ mass) (ha : q^2/h-q/n ≤ mass) :
    G n h y ≤ mass := by
  have hq0 : 0 ≤ q := (le_max_right _ _).trans hq
  have hq1 : max (v n y/h - 1/n) 0 ≤ max (q/h - 1/n) 0 :=
    max_le_max (subtract_same (div_le_div_of_nonneg_right hq hh.le) _) le_rfl
  refine (mul_le_mul hq hq1 (le_max_right _ _) hq0).trans ?_
  rcases le_total (q/h - 1/n) 0 with hz|hz
  · rw [max_eq_right hz, mul_zero]; exact hm
  · rw [max_eq_left hz, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one, ← sq]
    exact ha

theorem rises (hn : 1 < n) (hh : 0 < h) (a b : ℝ) :
    G n h a < G n h (max a b) ↔ a < b ∧ cut n h < b := by
  rcases le_or_gt b a with hba|hab
  · rw [max_eq_left hba]
    simp [not_lt.mpr hba]
  rw [max_eq_right hab.le, and_iff_right hab]
  have hn0 : 0 < n := by linarith
  have hnm : 0 < n-1 := by linarith
  constructor
  · intro l
    exact (positive hn hh).mp ((show 0 ≤ G n h a from
      mul_nonneg (le_max_right _ _) (le_max_right _ _)).trans_lt l)
  · intro l
    have pb := (passes hn hh).mpr l
    have vp : 0 < v n b := lt_trans (by positivity) ((lt_div_iff₀ hh).mp pb)
    have vp' : 0 < (n*b-1)/(n-1) := by
      unfold v at vp
      exact (lt_max_iff.mp vp).resolve_right (lt_irrefl _)
    have vab : v n a < v n b := by
      unfold v
      rw [max_eq_left vp'.le]
      exact max_lt (div_lt_div_of_pos_right
        (sub_lt_sub_right (mul_lt_mul_of_pos_left hab hn0) 1) hnm) vp'
    have hpos : 0 < max (v n b / h - 1/n) 0 :=
      lt_of_lt_of_le (sub_pos.mpr pb) (le_max_left _ _)
    have step : max (v n a/h-1/n) 0 ≤ max (v n b/h-1/n) 0 :=
      max_le_max (subtract_same (div_le_div_of_nonneg_right vab.le hh.le) _) le_rfl
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left step
      (show 0 ≤ v n a from le_max_right _ _)) (mul_lt_mul_of_pos_right vab hpos)

/-- Criterion for a strict gain from retaining the pivot alongside the additive input.
    This is a different score from the one in Theorem 7. -/
theorem gain (hn : 1 < n) (x L : ℝ) :
    G n 1 (max (x-L) 0) <
      G n 1 (max (max (x-L) 0) (max (x-(1-x)/n) 0)) ↔
      max (1-n*L) ((3*n-1)/(n*(n+1))) < x := by
  have hn0 : 0 < n := by linarith
  have hp := cut_pos hn (by norm_num : (0:ℝ) < 1)
  have cutb : cut n 1 < x-(1-x)/n ↔ (3*n-1)/(n*(n+1)) < x := by
    unfold cut
    field_simp
    constructor <;> intro H <;> linarith
  have beat : x-L < x-(1-x)/n ↔ 1-n*L < x := by
    field_simp
    constructor <;> intro H <;> linarith
  rw [rises hn (by norm_num : (0:ℝ)<1), max_lt_iff (a:=1-n*L), ← beat, ← cutb]
  rcases le_total (x-(1-x)/n) 0 with hz|hz
  · rw [max_eq_right hz]
    exact iff_of_false (fun h => (not_lt.mpr hp.le) h.2)
      (fun h => (not_lt.mpr (hz.trans hp.le)) h.2)
  rw [max_eq_left hz, max_lt_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hp.trans h.2⟩,h.2⟩⟩

/-- Only conditional on the earlier-slot inequalities and fallback identity.
    This theorem does not establish those premises for a VCVio execution. -/
theorem conditional_solver (hn : 1 < n) (hh : 0 < h) {q mass score a : ℝ}
    (hay : a ≤ y) (hq : 0 ≤ q) (hs : y ≤ q + (1-q)/n)
    (hm : 0 ≤ mass) (ha : q^2/h-q/n ≤ mass)
    (hsucc : score = mass + (1-mass)/n) :
    1/n + (1-1/n) * G n h a ≤ score := by
  have hn0 : 0 < n := by linarith
  have hnm : 0 < n-1 := by linarith
  have hv : v n a ≤ q := by
    refine max_le ((div_le_iff₀ hnm).mpr ?_) hq
    have hc := hay.trans hs
    field_simp at hc
    linarith
  have hg := clipped_step hh hv hm ha
  have hf : 0 ≤ 1 - 1/n := sub_nonneg.mpr ((div_le_iff₀ hn0).mpr (by linarith))
  rw [hsucc]
  calc
    _ ≤ 1/n + (1-1/n) * mass := add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hf)
    _ = _ := by ring

#print axioms ScoreReview.conditional_solver
#print axioms ScoreReview.comparison
#print axioms ScoreReview.clipped_step
#print axioms ScoreReview.G_mono
#print axioms ScoreReview.rises
#print axioms ScoreReview.gain
end
end ScoreReview
