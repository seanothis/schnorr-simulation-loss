import RepeatCost
import VCVio.CryptoFoundations.FiatShamir.Sigma.Stateful.Chain.Reduction

/-! Conditional integration target. SimGoal is a proposition, not a proof.
The goal makes no reference to a discrete-log experiment or its advantage. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open FiatShamir.Stateful
open scoped ENNReal
namespace ProjectB.RepeatCost
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

def simGame (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) : ProbComp Bool :=
  let B := adapt (scheme C (Bool × M)) A
  (cmaSim (Bool × M) (X × X) (ZMod n) (keyGen C) (simTranscript C)).runProb
    (cmaInit (Bool × M) (X × X) (ZMod n) (Stmt C) (ZMod n))
    (signedFreshAdv (sigma C) (keyGen C) (Bool × M) B)

/-- Open. Show that success on histories with no repeated signing address is
dominated by the actual labelled simulator. No need to bound success once
an address has repeated. -/
def SimGoal (M : Type) [DecidableEq M] : Prop :=
  ∀ (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ),
    (∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h) →
    h ≤ Fintype.card (EvenNonce C) →
    mean (fun k : EvenNonce C => clean C k (A.main (publicKey C k)) empty []) ≤
      win (simGame C A)

omit [DecidableEq X] in
theorem loss_compare (s h : ℕ) :
    (↑(cost (Fintype.card (EvenNonce C)) n s h) : ℝ) +
      (s : ℝ)*(s-1 : ℝ)/2 / Fintype.card (EvenNonce C) ≤
    (↑(cost (Fintype.card (EvenNonce C)) n s h) : ℝ) +
      (s : ℝ)*(s+h) / Fintype.card (EvenNonce C) := by
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  nlinarith [show (0:ℝ) ≤ s*h by positivity]

def refinedLoss (s h : ℕ) : ℝ :=
  (↑(cost (Fintype.card (EvenNonce C)) n s h) : ℝ) +
    (s : ℝ)*(s-1 : ℝ)/2 / Fintype.card (EvenNonce C)

/-- Conditional final theorem. The upstream replay theorem, the final
verification slot and the same adapter are retained. -/
theorem conditional (bridge : SimGoal C M)
    (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := adapt (scheme C (Bool × M)) A
    let a := SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A -
      ENNReal.ofReal (refinedLoss C s h)
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod n)) ≤
      Pr{let x ← (dlogExperiment C (dlogOfKeyRecovery C
        (FiatShamir.cmaReduction (sigma C) (keyGen C) (Bool × M)
          (simTranscript C) B h)))}[x = true] := by
  let B := adapt (scheme C (Bool × M)) A
  have hc := (averaged_refined C A s h hq hh).trans (add_le_add (bridge A s h hq hh) le_rfl)
  rw [left_keys] at hc ⊢
  have cmp := pr_le_of_win (y := simGame C A) (δ := refinedLoss C s h) hc
  have hf := cmaSim_signedFreshAdv_le_fork (sigma C) (keyGen C) (Bool × M) B
    (simTranscript C) s h (bip_budget C A s h hq)
  have he := FiatShamir.euf_nma_bound (sigma C) (keyGen C) (Bool × M)
    (sigma_speciallySound C)
    (FiatShamir.cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B) h
  rw [hardRelationExperiment_eq_dlog] at he
  have lower := (tsub_le_iff_right.mpr cmp).trans hf
  refine le_trans ?_ he
  gcongr

end
end ProjectB.RepeatCost
#print ProjectB.RepeatCost.SimGoal
#check ProjectB.RepeatCost.conditional
#print axioms ProjectB.RepeatCost.conditional
#print axioms ProjectB.RepeatCost.loss_compare
