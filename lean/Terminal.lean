import Games

/-! Exact final verification and comparison at termination. A replay at
a signed address cannot count as a fresh pair. An unsigned address uses
the original external table for both final checks, including a cache miss. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB

open CacheReview
noncomputable section

private lemma win_test_le {D : Type} [SampleableType D] [Fintype D] [Nonempty D]
    (v : Option D) (b : Bool) (f : D → Bool) :
    win ((fun e => !b && f e) <$> answer v) ≤ win (f <$> answer v) := by
  rw [← bind_pure_comp, ← bind_pure_comp, win_answer, win_answer, ← add_zero (pick v (fun e => win (pure (f e))))]
  apply pick_le_add
  intro e
  cases b <;> cases f e <;> simp [win_pure]

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

theorem terminal_win (z : Output M X n) (t : View M X n) (l : List (M × X × X))
    (ht : TwoLabels.Sound (model C d id) t) :
    win (leftGame C d (pure z) t) ≤ win (rightGame C d (pure z) t l) := by
  rcases z with ⟨m,c,r⟩
  simp only [leftGame, rightGame, routed_pure, withLog_pure, sourceEnd, targetEnd, exec_map,
    fresh_rev, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, verify_rom C d, verify_source]
  rw [show ((false,m),c) = label false (m,c) from rfl, verify_labelled]
  simp only [Functor.map_map]
  cases hs : t.S (m,c) with
  | none =>
    simp only [visible, hs, Option.none_or]
    exact win_test_le _ _ _
  | some e =>
    obtain ⟨r', hmem, hv⟩ := ht (m,c) e hs
    have hz : (!SignatureAlg.signingLogContains (logView t.L).reverse m (c,r) &&
        (model C d id).accept c e r) = false := by
      cases ha : (model C d id).accept c e r with
      | false => simp
      | true =>
        have he : r = r' := (model C d id).unique _ _ _ _ ha hv
        have hlog := (log_exact_rev t.L (m,c) r).mpr (he.symm ▸ hmem)
        simp only at hlog
        simp [hlog]
    simp only [visible, hs, Option.some_or, answer, map_pure, hz, win_pure,
      Bool.false_eq_true, ite_false]
    exact win_nonneg _

#print axioms terminal_win

end
end ProjectB
