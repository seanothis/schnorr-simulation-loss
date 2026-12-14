import BIP340Bridge

/-!
The quantified goal is a definition, not an axiom. The implication below
shows that this further lemma alone would suffice for the desired reduction.
Neither the finite-game proof nor the query-preservation proof assumes it.
-/

open Taproot Taproot.BIP340Security OracleSpec OracleComp
open scoped ENNReal

namespace ProjectB

noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

abbrev scheme (T : Type) := FiatShamir.inROM (sigma C) (keyGen C) T

def penalty (s h : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((TwoLabels.cost (Fintype.card (EvenNonce C)) n s h : ℚ) : ℝ)

/-- The open semantic-transfer statement. No proof is asserted here. -/
def TransferGoal (T : Type) [DecidableEq T] : Prop :=
  ∀ (A : SignatureAlg.StrongUnforgeableAdversary (scheme C T)) (s h : ℕ),
    (∀ pk, FiatShamir.signHashQueryBound T (A.main pk) s h) →
    h ≤ Fintype.card (EvenNonce C) →
    SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) T) A ≤
    SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) (Bool × T))
      (adapt (scheme C (Bool × T)) A) + penalty C s h

/-- Conditional composition only. The first premise is the missing lemma. -/
theorem conditional_bound (bridge : TransferGoal C M)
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
          (simTranscript C) B h)))}[x = true] := by
  let B := adapt (scheme C (Bool × M)) A
  have hb := bip_budget C A s h hQ
  have hx := tsub_le_iff_right.mpr (bridge A s h hQ hh)
  refine le_trans ?_ (euf_cma_dlog C (Bool × M) B s h hb)
  gcongr

#print TransferGoal
#check conditional_bound
#print axioms conditional_bound
end
end ProjectB
