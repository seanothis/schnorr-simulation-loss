import FirstH
import Ceiling

/-! Marginalising the restricted classifier bound over the generated key. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp FiatShamir
open scoped ENNReal

namespace ProjectB.Early
open ProjectB.SolverCheck
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) (M : Type) [DecidableEq M]
    (B : SignatureAlg.ManagedRoNmaAdversary (inROM (sigma C) (keyGen C) M)) (h : ℕ)

local instance selectedChalUniform : UniformAnswerMeasure (Unit →ₒ ZMod n) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- Classified success with an index below the budget, conditional on the public key. -/
def selected (pk : Stmt C) : ℝ≥0∞ :=
  Pr{let x ← Fork.runTrace (sigma C) (keyGen C) M B pk}[
    (Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h x).isSome ∧
    Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h x ≠ some (Fin.last h)]

/-- The selected probability averaged over the actual key-generation procedure. -/
def average : ℝ≥0∞ :=
  let : MeasurableSpace (Stmt C × ZMod n) := ⊤
  ∫⁻ t, selected C M B h t.1 ∂𝒟[(keyGen C).gen]

theorem average_le_one : average C M B h ≤ 1 := by
  let : MeasurableSpace (Stmt C × ZMod n) := ⊤
  calc
    _ ≤ ∫⁻ _t, 1 ∂𝒟[(keyGen C).gen] :=
      MeasureTheory.lintegral_mono fun _ => prEvent_le_one _
    _ ≤ 1 := by
      rw [MeasureTheory.lintegral_const, one_mul]
      exact evalDist_apply_univ_le_one _

private def mass : ℝ≥0∞ :=
  let : MeasurableSpace (Stmt C × ZMod n) := ⊤
  ∫⁻ t, Pr{let r ← attempt C B h t.1}[r.isSome] ∂𝒟[(keyGen C).gen]

private theorem mass_eq : (mass C M B h).toReal = forkMass C B h := by
  let : MeasurableSpace (Stmt C × ZMod n) := ⊤
  let g := fun t : Stmt C × ZMod n => Pr{let r ← attempt C B h t.1}[r.isSome]
  let f := fun t : Stmt C × ZMod n => simulateQ
    (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ ZMod n)))
    (Option.isSome <$> attempt C B h t.1)
  have f_eq (t : Stmt C × ZMod n) : Pr{let b ← f t}[b = true] = g t := by
    have v := (Fork.simulateQ_uniformImpl_evalDistEq (Chal := ZMod n)
      (Option.isSome <$> attempt C B h t.1)).prEvent_eq (· = true)
    simp only [prEvent_map] at v
    exact v
  have e : win ((keyGen C).gen >>= f) = (mass C M B h).toReal := by
    unfold win
    rw [prEvent_bind_eq_lintegral_of_discrete]
    simp_rw [f_eq]
    rfl
  rw [← e, win_congr ((key_law C).bind_left f)]
  simp only [bind_assoc, pure_bind]
  rw [win_uniform]
  simp_rw [win, f_eq]
  rfl

private theorem mass_cap : mass C M B h ≤ 1 - (n:ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Stmt C × ZMod n) := ⊤
  calc
    _ ≤ ∫⁻ _t, 1 - (n:ℝ≥0∞)⁻¹ ∂𝒟[(keyGen C).gen] := by
      refine MeasureTheory.lintegral_mono fun t => ?_
      have aux := ceiling (Fork.runTrace (sigma C) (keyGen C) M B t.1)
        (nmaForkBudget h) (Sum.inr ()) (Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h)
      simpa only [show Fintype.card ((Fork.wrappedSpec (ZMod n)).Range (Sum.inr ())) = n from
        ZMod.card n] using! aux
    _ ≤ _ := by
      rw [MeasureTheory.lintegral_const]
      exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- Upper bound from the second focused answer, averaged over keys. -/
theorem mass_upper : forkMass C B h ≤ 1 - 1/(n:ℝ) := by
  have hn : (1:ℝ≥0∞) ≤ n := by exact_mod_cast (Fact.out : n.Prime).one_le
  have le : (n:ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hn
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top (show 1 - (n:ℝ≥0∞)⁻¹ ≤ 1 from tsub_le_self)
  have aux := ENNReal.toReal_mono fin (mass_cap C M B h)
  rwa [mass_eq, ENNReal.toReal_sub_of_le le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at aux

/-- The selected-event fork inequality, averaged over keys. The right-hand side
is acceptance of the original contextual fork at its original budget. -/
theorem mass_lower (hpos : 0 < h) :
    (average C M B h).toReal ^ 2 / (h:ℝ) - (average C M B h).toReal / n ≤
      forkMass C B h := by
  let : MeasurableSpace (Stmt C × ZMod n) := ⊤
  let main := fun t : Stmt C × ZMod n => Fork.runTrace (sigma C) (keyGen C) M B t.1
  let cl := Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h
  let p := fun t : Stmt C × ZMod n => selected C M B h t.1
  let g := fun t : Stmt C × ZMod n => Pr{let r ← attempt C B h t.1}[r.isSome]
  have point (t : Stmt C × ZMod n) : p t * (p t / (h : ℝ≥0∞) - (n:ℝ≥0∞)⁻¹) ≤ g t := by
    have hit : CfReachable (main t) (nmaForkBudget h) (Sum.inr ()) cl :=
      Fork.runTrace_forkPoint_CfReachable (sigma C) (keyGen C) M B h t.1
    have aux := first_slots (main t) (nmaForkBudget h)
      (Sum.inr ()) cl hit.toPathCfReachable hpos
    simpa only [show nmaForkBudget h (Sum.inr ()) = h from rfl,
      show Fintype.card ((Fork.wrappedSpec (ZMod n)).Range (Sum.inr ())) = n from
        ZMod.card n] using! aux
  let a := average C M B h
  have bound : a * (a / (h:ℝ≥0∞) - (n:ℝ≥0∞)⁻¹) ≤ mass C M B h :=
    OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete
      (keyGen C).gen p g _ _ (fun t => prEvent_le_one _) point
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((mass_cap C M B h).trans tsub_le_self)
  have aux := ENNReal.toReal_mono hfin bound
  rw [mass_eq, ENNReal.toReal_mul] at aux
  have divfin : a / (h:ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (average_le_one C M B h))
      (by exact_mod_cast hpos.ne')
  calc
    _ = a.toReal * ((a / (h:ℝ≥0∞)).toReal - ((n:ℝ≥0∞)⁻¹).toReal) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      dsimp only [a]
      ring
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) aux
      rcases le_total ((n:ℝ≥0∞)⁻¹) (a / (h:ℝ≥0∞)) with hl|hl
      · exact le_of_eq (ENNReal.toReal_sub_of_le hl divfin).symm
      · exact (sub_nonpos.mpr (ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr
            (show (1:ℝ≥0∞) ≤ n by exact_mod_cast (Fact.out : n.Prime).one_le))) hl)).trans
            ENNReal.toReal_nonneg

#print axioms average_le_one
#print axioms mass_lower
#print axioms mass_upper
end
end ProjectB.Early
