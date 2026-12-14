import TableWitness
import Live
import Blind

/- Existence and separation tests at the level of the submitted typed games.
All quantities refer to a five-element abstract model. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp FiatShamir
open ProjectB ProjectB.Sharp ProjectB.SolverCheck ProjectB.Early Referee
namespace ProjectA.Check
noncomputable section

/-- A single admissible witness, all signing budgets, same named solver
and the actual accepted mass. No assumption of the antecedent x=1. -/
theorem one_hash_test :
    ∃ A : Caller tiny Bool, (∀ s, Bounded tiny A s 1) ∧ strong tiny A = 1 ∧
      simulated tiny A = 1 ∧
      let B := RepeatCost.memoAdapt (scheme tiny (Bool × Bool)) A
      let T := cmaToNmaAdv (sigma tiny) (keyGen tiny) (Bool × Bool) (simTranscript tiny) B
      forkMass tiny T 1 = 4/5 ∧
        win (dlogExperiment tiny (dlogOfKeyRecovery tiny
          (cmaReduction (sigma tiny) (keyGen tiny) (Bool × Bool) (simTranscript tiny) B 1))) =
          21/25 := by
  obtain ⟨A,hb,hx,hy⟩ := one_case
  refine ⟨A,hb,hx,hy,?_,?_⟩
  · exact (full_mass tiny A 0 (hb 0) hx).trans (by norm_num)
  · exact (one_hash tiny A 0 (hb 0) hx).1.trans (by norm_num)

/-- A single admissible caller disproves equality of the certified
inputs, even though Theorem 9 gives equality of the clipped scores. -/
theorem plateau_test :
    ∃ A : Caller tiny Bool, Bounded tiny A 1 2 ∧ strong tiny A = 1/5 ∧
      (certified tiny A 1 2 1).toReal = 0 ∧
      (certified tiny A 1 2 5).toReal = 1/25 ∧
      ScoreReview.G 5 2 (certified tiny A 1 2 1).toReal =
        ScoreReview.G 5 2 (certified tiny A 1 2 5).toReal := by
  obtain ⟨A,hb,hx,hu,hv⟩ := input_separation
  refine ⟨A,hb,hx,hu,hv,?_⟩
  have E := ProjectB.Early.many_equal tiny A 1 2 le_rfl (by rw [twoSlots])
  exact (E 1 zero_lt_one).trans (E 5 (by norm_num)).symm

/-- The extra raw-response control really is instantiated with a singleton
message type and a positive gap, with zero external hash queries. -/
theorem blind_test :
    ∃ A : Caller tiny Unit, Bounded tiny A 2 0 ∧
      strong tiny A = 1/10 ∧ simulated tiny A = 1/10 ∧
      win (RepeatCost.simGame tiny A) = 1/50 := by
  obtain ⟨A,hb,hx,hy,hr,_⟩ := ProjectB.Blind.separation tiny () (by rw [twoSlots])
  refine ⟨A,hb,hx.trans ?_,hy.trans (hx.trans ?_),hr.trans ?_⟩ <;> norm_num [twoSlots]


/-- For Table 1, row three, the support input labelled pivot equals the
actual simulated success of the same caller. This is equality in the
input comparison only. No equality claim about its fork mass follows. -/
theorem gain_example :
    ∃ A : Caller tiny Bool, Bounded tiny A 2 1 ∧ strong tiny A = 12/25 ∧
      simulated tiny A = 47/125 ∧
      (certified tiny A 2 1 1).toReal = 9/25 ∧
      (certified tiny A 2 1 (5/6)).toReal = simulated tiny A ∧
      ScoreReview.F 5 1 (certified tiny A 2 1 1).toReal = 0 ∧
      ScoreReview.F 5 1 (certified tiny A 2 1 (5/6)).toReal = 0 ∧
      ScoreReview.G 5 1 (certified tiny A 2 1 1).toReal = 0 ∧
      ScoreReview.G 5 1 (certified tiny A 2 1 (5/6)).toReal = 11/2500 := by
  obtain ⟨A,hb,hx,hy,_⟩ := row_three
  have E (w : ℝ) : (certified tiny A 2 1 w).toReal =
      max (max (12/25 - value 2 5 2 1 1) 0)
          (max ((12/25 - value 2 5 2 1 w) / w) 0) := by
    change (max (ProjectB.Impact.base tiny A 2 1) _).toReal = _
    rw [ProjectB.Impact.base_real, ENNReal.toReal_max ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', twoSlots, hx]
  have a : (certified tiny A 2 1 1).toReal = 9/25 := by rw [E]; norm_num [value, max_def]
  have b : (certified tiny A 2 1 (5/6)).toReal = 47/125 := by rw [E]; norm_num [value, max_def]
  refine ⟨A,hb,hx,hy,a,b.trans hy.symm,?_⟩
  norm_num [a,b,ScoreReview.F,ScoreReview.G,ScoreReview.v,max_def]

#print axioms gain_example
#print axioms one_hash_test
#print axioms plateau_test
#print axioms blind_test
end
end ProjectA.Check
