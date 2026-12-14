import Adaptive
import Bound
import Adapter
import Taproot.BIP340Security
import Taproot.Secp256k1

/-! Instantiation with the actual BIP340 sigma verifier. The finite games
and the VCVio experiments are kept separate. The missing transfer between
the two semantics is not an assumption of any result here. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp

namespace ProjectB

variable {n : ℕ} [Fact n.Prime] {E X M D : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X)

/-- Unique responses hold for the actual verification predicate, including
the public-key check, for all statements and commitments. -/
theorem unique : (sigma C).UniqueResponses := by
  intro P c e s t hs ht
  simp only [sigma, Bool.and_eq_true, decide_eq_true_eq] at hs ht
  have he := hs.2.symm.trans ht.2
  exact C.mulG_injective (sub_left_injective (Option.some.inj he))

/-- The signer uses a fresh uniform even scalar. Only the challenge decoder
is parameterized. In particular it need not be injective. -/
noncomputable def model (d : EvenNonce C) (decode : D → ZMod n) :
    TwoLabels.Protocol (EvenNonce C) (X × X) D (ZMod n) where
  com k := (C.x (C.mulG k.1), C.x (C.mulG d.1))
  reply k z := k.1 + decode z * d.1
  accept c z s := (sigma C).verify ⟨C.mulG d.1,d.1,rfl⟩ c (decode z) s
  inj := by
    intro k j h
    exact Subtype.ext (C.mulG_injective (C.eq_of_x_eq k.2.1 j.2.1 (congrArg Prod.fst h)
      (k.2.2.trans j.2.2.symm)))
  correct := by
    intro k z
    simp [sigma, map_add, C.val_smul_mulG, C.liftX_x _ k.2.1 k.2.2]
  unique := by
    intro c z s t
    exact unique C _ c (decode z) s t

/-- Equality in distribution of the actual commitment step including its
private state, before consulting any (possibly populated) oracle. -/
theorem commitment_law (d : EvenNonce C) :
    (sigma C).commit ⟨C.mulG d.1,d.1,rfl⟩ d.1 =ᵈ (do
      let k ← $ᵗ (EvenNonce C)
      pure ((model C d id).com k, k.1)) := by
  let f := fun k : EvenNonce C =>
    (pure ((model C d id).com k, k.1) : ProbComp _)
  have he : (sigma C).commit ⟨C.mulG d.1,d.1,rfl⟩ d.1 =
      (BIP340Security.normalize C <$> ($ᵗ (NonzeroScalar n) : ProbComp _)) >>= f := by
    simp [sigma, f, model, BIP340Security.normalize, C.x_evenScalar]
  rw [he]
  exact EvalDistEq.bind_left (normalize_uniform C) f

omit [DecidableEq X] in
/-- The actual distribution of generated key pairs is the uniform mixture
of the fixed-key instances used in the finite analysis. -/
theorem key_law :
    (keyGen C).gen =ᵈ (do
      let d ← $ᵗ (EvenNonce C)
      pure ((⟨C.mulG d.1,d.1,rfl⟩ : Stmt C), d.1)) := by
  let f := fun d : EvenNonce C =>
    (pure ((⟨C.mulG d.1,d.1,rfl⟩ : Stmt C), d.1) : ProbComp _)
  have he : (keyGen C).gen =
      (BIP340Security.normalize C <$> ($ᵗ (NonzeroScalar n) : ProbComp _)) >>= f := by
    simp [keyGen, f, BIP340Security.normalize]
  rw [he]
  exact EvalDistEq.bind_left (normalize_uniform C) f

/-- Finite-game result for the BIP340 predicate and all message types. -/
theorem finite_bip [DecidableEq M] [Fintype D] [Nonempty D]
    (d : EvenNonce C) (decode : D → ZMod n)
    {x : TwoLabels.Tree M (X × X) D (ZMod n)} {s h : ℕ}
    (hx : TwoLabels.Within x s h) (hh : h ≤ Fintype.card (EvenNonce C)) :
    TwoLabels.run (model C d decode) false x TwoLabels.empty ≤
      TwoLabels.run (model C d decode) true x TwoLabels.empty +
        TwoLabels.cost (Fintype.card (EvenNonce C)) (Fintype.card D) s h :=
  TwoLabels.adaptive (model C d decode) hx hh

/-- The query-preserving adapter at exactly the pinned signature types. -/
theorem bip_budget [DecidableEq M]
    (A : SignatureAlg.StrongUnforgeableAdversary (FiatShamir.inROM (sigma C) (keyGen C) M))
    (s h : ℕ) (hQ : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h) :
    ∀ pk, FiatShamir.signHashQueryBound (Bool × M)
      ((adapt (FiatShamir.inROM (sigma C) (keyGen C) (Bool × M)) A).main pk) s h :=
  budget _ A s h hQ

-- Concrete proof terms. The digest case concerns only a uniform raw
-- challenge input reduced modulo n. No SHA or nonce derivation is assumed.
section
open Taproot.Secp256k1

theorem finiteDigest (msg : Type) [DecidableEq msg] (d : EvenNonce secp256k1)
    (x : TwoLabels.Tree msg (F × F) (Fin (2^256)) (ZMod Secp256k1.n)) (s h : ℕ)
    (hx : TwoLabels.Within x s h) (hh : h ≤ Fintype.card (EvenNonce secp256k1)) :
    let P := model secp256k1 d (fun z : Fin (2^256) => (z.val : ZMod Secp256k1.n))
    TwoLabels.run P false x TwoLabels.empty ≤ TwoLabels.run P true x TwoLabels.empty +
      TwoLabels.cost (Fintype.card (EvenNonce secp256k1)) (Fintype.card (Fin (2^256))) s h :=
  finite_bip secp256k1 d (fun z : Fin (2^256) => (z.val : ZMod Secp256k1.n))
    (x := x) (s := s) (h := h) hx hh

open scoped ENNReal

/-- An explicit ordinary specialization for inspection. -/
theorem ordinaryReduction (msg : Type) [DecidableEq msg]
    (B : SignatureAlg.UnforgeableAdversary (FiatShamir.inROM
      (sigma secp256k1) (keyGen secp256k1) msg))
    (s h : ℕ) (hb : ∀ pk, FiatShamir.signHashQueryBound msg (B.main pk) s h) :
    let a := SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := F × F) (Chal := ZMod Secp256k1.n) msg) B -
      (s : ℝ≥0∞) * (s + h) * (2 / ((Secp256k1.n - 1 : ℕ) : ℝ≥0∞))
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod Secp256k1.n)) ≤
      Pr{let x ← (dlogExperiment secp256k1 (dlogOfKeyRecovery secp256k1
        (FiatShamir.cmaReduction (sigma secp256k1) (keyGen secp256k1) msg
          (simTranscript secp256k1) B h)))}[x = true] :=
  euf_cma_dlog secp256k1 msg B s h hb

#check finiteDigest
#check ordinaryReduction
#print axioms unique
#print axioms model
#print axioms key_law
#print axioms commitment_law
#print axioms finite_bip
#print axioms bip_budget
#print axioms finiteDigest
#print axioms ordinaryReduction
#print axioms Taproot.BIP340Security.euf_cma_dlog
#print axioms Taproot.BIP340Security.normalize_uniform
#print axioms Taproot.BIP340Security.sigma_verify_eq_verify
#print axioms Taproot.Secp256k1.n_smul_G

end
end ProjectB
