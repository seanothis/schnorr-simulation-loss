import AdaptiveVCV
import Keys

/-! Discharge the original proposition from Milestone.lean on VCVio's actual
experiments. Neither the adversary interface nor the loss is redefined. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open scoped ENNReal
namespace ProjectB
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) (M : Type) [DecidableEq M]

theorem transfer : TransferGoal C M := by
  intro A s h hq hh
  rw [left_keys, right_keys]
  unfold penalty
  apply pr_le_of_win
  rw [win_uniform, win_uniform]
  exact mean_le_add _ _ _ (fun d => fixed_transfer C d (A.main (publicKey C d)) s h
    (hq (publicKey C d)) hh)

/-- The same adapter preserves both structural budgets and attains the stated
bound in VCVio. No premise asserts any relation between the two experiments. -/
theorem transfer_and_budgets
    (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := adapt (scheme C (Bool × M)) A
    (∀ pk, FiatShamir.signHashQueryBound (Bool × M) (B.main pk) s h) ∧
    SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A ≤
    SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) (Bool × M)) B + penalty C s h :=
  ⟨bip_budget C A s h hQ, transfer C M A s h hQ hh⟩

/-- Single-key classical uniform-scalar ROM reduction. -/
theorem strong_reduction
    (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := adapt (scheme C (Bool × M)) A
    let a := SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A -
      penalty C s h - (s : ℝ≥0∞) * (s + h) * (2 / ((n - 1 : ℕ) : ℝ≥0∞))
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod n)) ≤
      Pr{let x ← (dlogExperiment C (dlogOfKeyRecovery C
        (FiatShamir.cmaReduction (sigma C) (keyGen C) (Bool × M)
          (simTranscript C) B h)))}[x = true] :=
  conditional_bound C (transfer C M) A s h hQ hh

section concrete
open Taproot.Secp256k1

theorem secp_transfer : TransferGoal secp256k1 M :=
  transfer secp256k1 M

theorem secp_strong_reduction
    (A : SignatureAlg.StrongUnforgeableAdversary (scheme secp256k1 M)) (s h : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce secp256k1)) :
    let B := adapt (scheme secp256k1 (Bool × M)) A
    let a := SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := F × F) (Chal := ZMod Secp256k1.n) M) A -
      penalty secp256k1 s h - (s : ℝ≥0∞) * (s + h) * (2 / ((Secp256k1.n - 1 : ℕ) : ℝ≥0∞))
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod Secp256k1.n)) ≤
      Pr{let x ← (dlogExperiment secp256k1 (dlogOfKeyRecovery secp256k1
        (FiatShamir.cmaReduction (sigma secp256k1) (keyGen secp256k1) (Bool × M)
          (simTranscript secp256k1) B h)))}[x = true] :=
  strong_reduction secp256k1 M A s h hQ hh

end concrete
#check transfer
#check transfer_and_budgets
#check strong_reduction
#check secp_transfer
#check secp_strong_reduction
#print axioms transfer
#print axioms transfer_and_budgets
#print axioms strong_reduction
#print axioms secp_transfer
#print axioms secp_strong_reduction
end
end ProjectB
