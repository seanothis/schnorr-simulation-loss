import CacheReview
import VCVio.OracleComp.Constructions.UniformFinMeasure
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
The actual VCVio probability of the true event, written as a real for
finite averaging. Every event has probability at most one, so passing to
the reals is faithful, including at the endpoints zero and one.
-/
open OracleSpec OracleComp
open scoped ENNReal

namespace ProjectB

noncomputable def win (x : ProbComp Bool) : ℝ := (Pr{let b ← x}[b = true]).toReal

theorem win_nonneg (x : ProbComp Bool) : 0 ≤ win x := ENNReal.toReal_nonneg

theorem win_le_one (x : ProbComp Bool) : win x ≤ 1 := by
  unfold win
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (prEvent_le_one _)).trans_eq ENNReal.toReal_one

theorem win_congr {x y : ProbComp Bool} (h : x =ᵈ y) : win x = win y :=
  congrArg ENNReal.toReal (h.prEvent_eq (· = true))

theorem win_pure (b : Bool) : win (pure b) = if b then 1 else 0 := by
  cases b <;> simp [win]

private theorem win_flat {D : Type} [Fintype D] (x : ProbComp D)
    (hx : ∀ a, Pr{let z ← x}[z = a] = (Fintype.card D : ℝ≥0∞)⁻¹)
    (f : D → ProbComp Bool) :
    win (x >>= f) = (∑ e : D, win (f e)) / Fintype.card D := by
  unfold win
  rw [prEvent_bind_eq_sum_fintype, ENNReal.toReal_sum
    (fun _ _ => ENNReal.mul_ne_top (prEvent_ne_top _) (prEvent_ne_top _))]
  simp only [hx, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

theorem win_uniform (D : Type) [SampleableType D] [Fintype D] (f : D → ProbComp Bool) :
    win (($ᵗ D : ProbComp D) >>= f) = (∑ e : D, win (f e)) / Fintype.card D :=
  win_flat _ SampleableType.prEvent_uniformSample_eq_singleton f

theorem win_query (n : ℕ) (f : Fin (n+1) → ProbComp Bool) :
    win ((unifSpec.query n : ProbComp (Fin (n+1))) >>= f) =
      (∑ e : Fin (n+1), win (f e)) / Fintype.card (Fin (n+1)) := by
  refine win_flat (ProbComp.uniformFin n) ?_ f
  intro i
  rw [ProbComp.prEvent_uniformFin]
  have hz : Finset.univ.filter (fun z : Fin (n+1) => z = i) = {i} := by
    ext z
    simp
  rw [hz]
  simp [one_div]

theorem pr_le_of_win {x y : ProbComp Bool} {δ : ℝ} (h : win x ≤ win y + δ) :
    Pr{let b ← x}[b = true] ≤ Pr{let b ← y}[b = true] + ENNReal.ofReal δ := by
  have ht := (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le
  simpa only [win, ENNReal.ofReal_toReal (prEvent_ne_top _)] using ht

#print axioms win_nonneg
#print axioms win_le_one
#print axioms win_congr
#print axioms win_pure
#print axioms win_uniform
#print axioms win_query
#print axioms pr_le_of_win

end ProjectB
