import Games

/-! Disintegrate both VCVio experiments over the actual normalized key law. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB

open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

private lemma average_keys (f : (Stmt C × ZMod n) → Ambient (M × X × X) (ZMod n) Bool)
    (g : EvenNonce C → ProbComp Bool)
    (hg : ∀ d, execROM ∅ (f (publicKey C d,d.1)) = g d) :
    (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M).evalDist
        ((scheme C M).keygen >>= f) {true} =
      Pr{let b ← (($ᵗ (EvenNonce C) : ProbComp _) >>= g)}[b = true] := by
  have h : execROM ∅ ((scheme C M).keygen >>= f) =ᵈ (($ᵗ (EvenNonce C) : ProbComp _) >>= g) := by
    rw [exec_bind]
    refine ((key_rom C (M:=M) ∅).bind_left _).trans ?_
    simp only [bind_assoc, pure_bind]
    simp_rw [publicKey] at hg
    simp_rw [hg]
    rfl
  rw [runtime_run, ← prEvent_eq_evalDist_singleton]
  exact h.prEvent_eq (· = true)

theorem left_keys (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) :
    SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A =
    Pr{let b ← (do let d ← $ᵗ (EvenNonce C)
                   leftGame C d (A.main (publicKey C d)) TwoLabels.empty)}[b = true] := by
  unfold SignatureAlg.strongUnforgeableAdvantage SignatureAlg.strongUnforgeableExperiment
  apply average_keys C
  intro d
  rw [leftGame, (CacheReview.init (M := M) (C := X × X) (D := ZMod n) (R := ZMod n)).2.1]
  simp only [TwoLabels.empty, logView, List.map_nil, List.reverse_nil, withLog_nil, sourceEnd,
    bind_pure_comp]
  congr 5
  funext z
  congr 1
  funext ok
  -- Congruence identifies the two decidable-equality implementations by subsingleton.
  congr 3

theorem right_keys (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) :
    SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) (Bool × M))
        (adapt (scheme C (Bool × M)) A) =
    Pr{let b ← (do let d ← $ᵗ (EvenNonce C)
                   rightGame C d (A.main (publicKey C d)) TwoLabels.empty [])}[b = true] := by
  unfold SignatureAlg.unforgeableAdvantage SignatureAlg.unforgeableExperiment
  apply average_keys C
  intro d
  rw [rightGame, (CacheReview.init (M := M) (C := X × X) (D := ZMod n) (R := ZMod n)).2.2]
  simp only [TwoLabels.empty, taggedLog, List.map_nil, List.reverse_nil, withLog_nil, targetEnd,
    bind_pure_comp]
  congr 5
  funext z
  congr 1
  funext ok
  -- Congruence identifies the two decidable-equality implementations by subsingleton.
  congr 3

#print axioms left_keys
#print axioms right_keys

end
end ProjectB
