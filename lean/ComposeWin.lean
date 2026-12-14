import Weighted
import Simulator

/-! Composition with Project B's original labelled adapter, then with the
memoising simulator adapter through RepeatCost.exact_advantage. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
open FiatShamir.Stateful
open scoped ENNReal
namespace ProjectB.TerminalLoss
open ProjectB.RepeatCost
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

def winPenalty (s h : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (loss (Fintype.card (EvenNonce C)) n s h 1)

/-- This ordinary experiment uses the original adapter. -/
theorem ordinary_win (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := adapt (scheme C (Bool × M)) A
    (∀ pk, FiatShamir.signHashQueryBound (Bool × M) (B.main pk) s h) ∧
    SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A ≤
    SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) (Bool × M)) B + winPenalty C s h := by
  refine ⟨bip_budget C A s h hq, ?_⟩
  rw [left_keys, right_keys]
  unfold winPenalty
  apply pr_le_of_win
  rw [win_uniform, win_uniform]
  exact mean_le_add _ _ _ (fun d => fixed_win C d (A.main (publicKey C d)) s h
    (hq (publicKey C d)) hh)

/-- The simulated experiment uses the memoising adapter. Both budgets survive. -/
theorem memo_win (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := memoAdapt (scheme C (Bool × M)) A
    (∀ pk, FiatShamir.signHashQueryBound (Bool × M) (B.main pk) s h) ∧
    SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A ≤
    Pr{let b ← experiment C B}[b = true] + winPenalty C s h := by
  refine ⟨memo_budget _ A s h hq, ?_⟩
  have ht := (ordinary_win C A s h hq hh).2
  rw [exact_advantage C A] at ht
  exact ht

/-- Compose with the same fork inequality as RepeatCost.memo_reduction. -/
theorem memo_win_reduction (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := memoAdapt (scheme C (Bool × M)) A
    let a := SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A - winPenalty C s h
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod n)) ≤
      Pr{let x ← (dlogExperiment C (dlogOfKeyRecovery C
        (FiatShamir.cmaReduction (sigma C) (keyGen C) (Bool × M)
          (simTranscript C) B h)))}[x = true] := by
  let B := memoAdapt (scheme C (Bool × M)) A
  obtain ⟨hb,cmp⟩ := memo_win C A s h hq hh
  have hf := cmaSim_signedFreshAdv_le_fork (sigma C) (keyGen C) (Bool × M) B
    (simTranscript C) s h hb
  have he := FiatShamir.euf_nma_bound (sigma C) (keyGen C) (Bool × M)
    (sigma_speciallySound C)
    (FiatShamir.cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B) h
  rw [hardRelationExperiment_eq_dlog] at he
  have lower := (tsub_le_iff_right.mpr cmp).trans hf
  refine le_trans ?_ he
  gcongr

#print axioms ordinary_win
#print axioms memo_win
#print axioms memo_win_reduction
end
end ProjectB.TerminalLoss
