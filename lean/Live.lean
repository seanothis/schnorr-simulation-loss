import Marginal
import LastSlot
import ScoreBridge
open Taproot Taproot.BIP340Security OracleSpec OracleComp FiatShamir MeasureTheory
open scoped ENNReal
namespace ProjectB.Early
open ProjectB.Sharp ProjectB.Impact
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]
local instance liveUniform : UniformAnswerMeasure (Unit →ₒ ZMod n) :=
  UniformAnswerMeasure.ofFiniteNonempty _
open SolverCheck

/-- Selecting the last possible index requires exhausting the pre-append budget.
Average the price of discarding it over the generated public key. -/
theorem classified (A : SignatureAlg.UnforgeableAdversary (inROM (sigma C) (keyGen C) M))
    (s h : ℕ) (hb : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h) :
    let B := cmaToNmaAdv (sigma C) (keyGen C) M (simTranscript C) A
    let q := (average C M B h).toReal
    (Fork.advantage (sigma C) (keyGen C) M B h).toReal ≤ q + (1-q)/n := by
  let : MeasurableSpace (Stmt C × ZMod n) := ⊤
  let B := cmaToNmaAdv (sigma C) (keyGen C) M (simTranscript C) A
  let cl := Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h
  let p := fun t : Stmt C × ZMod n =>
    Pr{let x ← Fork.runTrace (sigma C) (keyGen C) M B t.1}[(cl x).isSome]
  let q := fun t : Stmt C × ZMod n => selected C M B h t.1
  have ep : Fork.advantage (sigma C) (keyGen C) M B h = ∫⁻ t, p t ∂𝒟[(keyGen C).gen] := by
    rw [Fork.advantage, Fork.experiment, (Fork.simulateQ_uniformImpl_evalDistEq _).prEvent_eq,
      prEvent_bind_eq_lintegral_of_discrete, OracleComp.evalDist_liftComp_uniform]
    refine lintegral_congr fun t => ?_
    rcases t with ⟨pk,d⟩
    simp only [p, cl, prEvent_norm]
  have hi : (n:ℝ≥0∞) * Fork.advantage (sigma C) (keyGen C) M B h ≤
      1 + ((n-1 : ℕ):ℝ≥0∞) * average C M B h := by
    rw [ep]
    apply merge _ _ p q
    apply ae_evalDist_of_forall_mem_support
    rintro ⟨pk,w⟩ hw
    simp only [keyGen, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      Prod.mk.injEq] at hw
    obtain ⟨d, -, rfl, rfl⟩ := hw
    exact last_slot C A s h hb (BIP340Security.normalize C d)
  have hn := (Fact.out : n.Prime).one_le
  have qfin := ne_top_of_le_ne_top ENNReal.one_ne_top (average_le_one C M B h)
  have hf : 1 + ((n-1 : ℕ):ℝ≥0∞) * average C M B h ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by finiteness) qfin⟩
  have hr := ENNReal.toReal_mono hf hi
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top
    (ENNReal.mul_ne_top (by finiteness) qfin), ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sub hn, Nat.cast_one] at hr
  have hn' : (0:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).pos
  change (Fork.advantage (sigma C) (keyGen C) M B h).toReal ≤
    (average C M B h).toReal + (1-(average C M B h).toReal)/n
  field_simp
  linarith only [hr]

#print axioms classified

set_option maxHeartbeats 1100000 in
/-- The selected mass prices the last possible slot without identifying
the entire simulated law with the law of the classified trace. -/
theorem early_mass (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h) (hp : 0 < h) :
    let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
    let T := cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B
    ScoreReview.G n h (simulated C A) ≤ forkMass C T h := by
  let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
  let T := cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B
  let q := (average C (Bool × M) T h).toReal
  have hb := RepeatCost.memo_budget (scheme C (Bool × M)) A s h hq
  have hy : simulated C A ≤ q + (1-q)/n := by
    refine le_trans ?_ (classified C B s h hb)
    exact ENNReal.toReal_mono (show Fork.advantage (sigma C) (keyGen C) (Bool × M) T h ≠ ⊤ from prEvent_ne_top _)
      (Stateful.cmaSim_signedFreshAdv_le_fork (sigma C) (keyGen C) (Bool × M)
        B (simTranscript C) s h hb)
  have hn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  have hn0 : (0:ℝ) < n := by linarith
  have hv : ScoreReview.v n (simulated C A) ≤ q := by
    refine max_le ((div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr ?_) ENNReal.toReal_nonneg
    field_simp at hy
    linarith only [hy]
  refine ScoreReview.clipped_step (by exact_mod_cast hp : (0:ℝ)<h) hv ?_
    (mass_lower C (Bool × M) T h hp)
  unfold forkMass
  positivity

/-- Fallback-inclusive bound for the actual memoised solver at any lower
bound on simulated success. No restriction h ≤ K is needed until transfer. -/
theorem early_solver (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h) (hp : 0 < h)
    {t : ℝ} (ht : t ≤ simulated C A) :
    let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
    1/(n:ℝ) + (1 - 1/(n:ℝ)) * ScoreReview.G n h t ≤
      win (dlogExperiment C (dlogOfKeyRecovery C
        (cmaReduction (sigma C) (keyGen C) (Bool × M) (simTranscript C) B h))) := by
  have hn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  have hh : (0:ℝ) < h := by exact_mod_cast hp
  dsimp only
  unfold cmaReduction
  rw [solver_identity]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((ScoreReview.G_mono hn hh ht).trans (early_mass C A s h hq hp))
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn.le)))

/-- Both structural budgets and the improved certified solver guarantee. -/
theorem weighted (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h) (hp : 0 < h)
    (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 < w) :
    let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
    (∀ pk, signHashQueryBound (Bool × M) (B.main pk) s h) ∧
    1/(n:ℝ) + (1 - 1/(n:ℝ)) * ScoreReview.G n h (certified C A s h w).toReal ≤
      win (dlogExperiment C (dlogOfKeyRecovery C
        (cmaReduction (sigma C) (keyGen C) (Bool × M) (simTranscript C) B h))) := by
  obtain ⟨hb,cmp⟩ := weighted_transfer C A s h hq hh w hw
  exact ⟨hb, early_solver C A s h hq hp (ENNReal.toReal_mono (prEvent_ne_top _) cmp)⟩

/-- The mass premise left open by the earlier one-hash corollary. -/
theorem full_mass (A : Caller C M) (s : ℕ) (hq : Bounded C A s 1)
    (hx : strong C A = 1) :
    let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
    let T := cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B
    forkMass C T 1 = 1 - 1/(n:ℝ) := by
  let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
  let T := cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B
  refine le_antisymm (mass_upper C (Bool × M) T 1) ?_
  have h := early_mass C A s 1 hq zero_lt_one
  have hn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  have hm : (1:ℝ) - 1/n ≥ 0 := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn.le)
  rw [single_hash_full C A s hq hx, Nat.cast_one, ScoreReview.G, ScoreReview.v, mul_one,
    div_self (sub_ne_zero.mpr hn.ne'), max_eq_left zero_le_one, div_one, max_eq_left hm,
    one_mul] at h
  exact h

/-- The exact one-hash success and the maximum conventional score,
with no fork-mass or matching assumption. -/
theorem one_hash (A : Caller C M) (s : ℕ) (hq : Bounded C A s 1)
    (hx : strong C A = 1) :
    let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
    win (dlogExperiment C (dlogOfKeyRecovery C
      (cmaReduction (sigma C) (keyGen C) (Bool × M) (simTranscript C) B 1))) =
        1 - 1/(n:ℝ) + 1/(n:ℝ)^2 ∧
    IsGreatest {z : ℝ≥0∞ | ∃ w : ℝ, 0 < w ∧ forkScore n 1 (certified C A s 1 w) = z}
      (1 / (1 + 1 : ℝ≥0∞) - (n:ℝ≥0∞)⁻¹) :=
  one_hash_of_mass C A s hq hx (full_mass C A s hq hx)

#print axioms early_mass
#print axioms early_solver
#print axioms weighted
#print axioms full_mass
#print axioms one_hash
end
end ProjectB.Early
