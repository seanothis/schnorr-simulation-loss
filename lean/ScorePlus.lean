import SolverCheck

/-! Composition of the contextual-fork identity with the named reduction.
All statements in this file are unconditional modulo the printed hypotheses. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp FiatShamir
open scoped ENNReal

namespace ProjectB.SolverCheck
open ProjectB.Sharp ProjectB.Impact
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

local instance countedChalUniform : UniformAnswerMeasure (Unit →ₒ ZMod n) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- Conventional score applied to first classification bounds the contextual
fork itself, with no extraction or fallback at this point. -/
theorem fork_mass_lower
    (B : SignatureAlg.ManagedRoNmaAdversary (inROM (sigma C) (keyGen C) M))
    (h : ℕ) :
    (forkScore n h (Fork.advantage (sigma C) (keyGen C) M B h)).toReal ≤
      forkMass C B h := by
  let : MeasurableSpace (Stmt C × ZMod n) := ⊤
  let main := fun t : Stmt C × ZMod n => Fork.runTrace (sigma C) (keyGen C) M B t.1
  let cl := Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h
  let p := fun t : Stmt C × ZMod n => Pr{let x ← main t}[(cl x).isSome]
  let g := fun t : Stmt C × ZMod n => Pr{let r ← attempt C B h t.1}[r.isSome]
  let f := fun t : Stmt C × ZMod n => simulateQ
    (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ ZMod n)))
    (Option.isSome <$> attempt C B h t.1)
  have f_eq (t : Stmt C × ZMod n) : Pr{let b ← f t}[b = true] = g t := by
    have v := (Fork.simulateQ_uniformImpl_evalDistEq (Chal := ZMod n)
      (Option.isSome <$> attempt C B h t.1)).prEvent_eq (· = true)
    simp only [prEvent_map] at v
    exact v
  have avg : (∫⁻ t, g t ∂𝒟[(keyGen C).gen]).toReal = forkMass C B h := by
    have e : win ((keyGen C).gen >>= f) = (∫⁻ t, g t ∂𝒟[(keyGen C).gen]).toReal := by
      unfold win
      rw [prEvent_bind_eq_lintegral_of_discrete]
      simp_rw [f_eq]
    rw [← e, win_congr ((key_law C).bind_left f)]
    simp only [bind_assoc, pure_bind]
    rw [win_uniform]
    simp_rw [win, f_eq]
    rfl
  have ep : Fork.advantage (sigma C) (keyGen C) M B h = ∫⁻ t, p t ∂𝒟[(keyGen C).gen] := by
    rw [Fork.advantage, Fork.experiment, (Fork.simulateQ_uniformImpl_evalDistEq _).prEvent_eq,
      prEvent_bind_eq_lintegral_of_discrete, OracleComp.evalDist_liftComp_uniform]
    refine MeasureTheory.lintegral_congr fun t => ?_
    rcases t with ⟨pk,d⟩
    simp only [p, main, cl, prEvent_norm]
  have point (t : Stmt C × ZMod n) : p t * (p t / (h + 1 : ℝ≥0∞) - (n:ℝ≥0∞)⁻¹) ≤ g t := by
    have hit : CfReachable (main t) (nmaForkBudget h) (Sum.inr ()) cl :=
      Fork.runTrace_forkPoint_CfReachable (sigma C) (keyGen C) M B h t.1
    have aux := le_prEvent_isSome_contextFork (main t) (nmaForkBudget h)
      (Sum.inr ()) cl hit.toPathCfReachable
    simpa only [p, g, cl, main, attempt, prEvent_isSome_eq_sum,
      show nmaForkBudget h (Sum.inr ()) = h from rfl, Nat.cast_add, Nat.cast_one,
      show Fintype.card ((Fork.wrappedSpec (ZMod n)).Range (Sum.inr ())) = n from
        ZMod.card n] using! aux
  have mass := OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete
    (keyGen C).gen p g _ _ (fun t => prEvent_le_one _) point
  have hfin : (∫⁻ t, g t ∂𝒟[(keyGen C).gen]) ≠ ⊤ := by
    have e : Pr{let b ← ((keyGen C).gen >>= f)}[b = true] = ∫⁻ t, g t ∂𝒟[(keyGen C).gen] := by
      rw [prEvent_bind_eq_lintegral_of_discrete]
      simp_rw [f_eq]
    rw [← e]
    exact prEvent_ne_top _
  rw [← avg, ep]
  exact ENNReal.toReal_mono hfin mass

omit [Fact n.Prime] in
/-- For inputs at most one the conventional score is strictly below one.
The positive-part operation in the score is ENNReal subtraction. -/
theorem below_one (h : ℕ) {a : ℝ≥0∞} (ha : a ≤ 1) :
    forkScore n h a < 1 := by
  refine lt_of_le_of_lt (fork_mono n h ha) ?_
  simp only [forkScore, one_mul]
  have ba : 1 / ((h:ℝ≥0∞) + 1) ≤ 1 := by
    rw [one_div]
    exact ENNReal.inv_le_one.mpr (le_add_self)
  refine lt_of_le_of_lt (tsub_le_tsub_right ba _) ?_
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)

/-- At every admissible positive weight the exact same named discrete-log solver
has a strictly larger certified lower bound after accounting for the fallback.
The gain is unconditional and includes a blind uniform guess. -/
theorem score_plus (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 < w) :
    let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
    let F := (forkScore n h (certified C A s h w)).toReal
    F < 1/(n:ℝ) + (1 - 1/(n:ℝ)) * F ∧
    1/(n:ℝ) + (1 - 1/(n:ℝ)) * F ≤
      win (dlogExperiment C (dlogOfKeyRecovery C
        (cmaReduction (sigma C) (keyGen C) (Bool × M) (simTranscript C) B h))) := by
  let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
  let T := cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B
  let a := certified C A s h w
  let p := Fork.advantage (sigma C) (keyGen C) (Bool × M) T h
  obtain ⟨hb,cmp⟩ := weighted_transfer C A s h hq hh w hw
  have hap : a ≤ p := cmp.trans (FiatShamir.Stateful.cmaSim_signedFreshAdv_le_fork
    (sigma C) (keyGen C) (Bool × M) B (simTranscript C) s h hb)
  have hp : p ≤ 1 := prEvent_le_one _
  have lt1 : (forkScore n h a).toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (below_one h (hap.trans hp)).le)
      ENNReal.one_ne_top).mpr (below_one h (hap.trans hp))
  have bm : (forkScore n h a).toReal ≤ forkMass C T h :=
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (below_one h hp).le) (fork_mono n h hap)).trans (fork_mass_lower C T h)
  have hn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  constructor
  · have hs := mul_pos (show (0:ℝ) < 1/n by positivity) (sub_pos.mpr lt1)
    change (forkScore n h a).toReal < 1/(n:ℝ) + (1 - 1/(n:ℝ)) * (forkScore n h a).toReal
    linarith only [hs]
  · unfold cmaReduction
    rw [solver_identity]
    exact add_le_add_right (mul_le_mul_of_nonneg_left bm
      (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hn.le |>.trans (by norm_num)))) _

#print axioms fork_mass_lower
#print axioms below_one
#print axioms score_plus
end
end ProjectB.SolverCheck
