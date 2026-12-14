import AdaptiveVCV

/-!
Empty-reserve terminal bound for the actual typed VCVio game.
At a signed address, a valid response is already logged. At every other
address, the absence of pending queries forces a uniform final challenge.
-/

open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.TerminalLoss
open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

/-- At fixed commitment and response there is at most one accepting scalar
challenge. The commitment is arbitrary, including those outside the image
of the signer. The nonzero normalized key is essential. -/
theorem challenge_unique (c : X × X) (r : ZMod n) {e e' : ZMod n}
    (h : (model C d id).accept c e r = true)
    (h' : (model C d id).accept c e' r = true) : e = e' := by
  have hd : d.1 ≠ 0 := fun hz => d.2.1 (by rw [hz, map_zero])
  simp only [model, id, sigma, Bool.and_eq_true, decide_eq_true_eq] at h h'
  have eq : e.val • C.mulG d.1 = e'.val • C.mulG d.1 :=
    sub_right_injective (Option.some.inj (h.2.symm.trans h'.2))
  rw [C.val_smul_mulG, C.val_smul_mulG] at eq
  exact mul_right_cancel₀ hd (C.mulG_injective eq)

/-- Average over a fresh, uniform scalar challenge. -/
theorem fresh_bound (c : X × X) (r : ZMod n) :
    mean (fun z => if (model C d id).accept c z r then 1 else 0) ≤ 1 / (n : ℝ) := by
  by_cases hx : ∃ e, (model C d id).accept c e r = true
  · obtain ⟨e, he⟩ := hx
    have only (z : ZMod n) : (model C d id).accept c z r = true ↔ z = e :=
      ⟨fun hz => challenge_unique C d c r hz he, fun hz => hz.symm ▸ he⟩
    simp [mean, only, ZMod.card]
  · have none (z : ZMod n) : (model C d id).accept c z r = false :=
      Bool.eq_false_iff.mpr (fun hz => hx ⟨z,hz⟩)
    simp only [none, Bool.false_eq_true, ite_false, mean_const]
    positivity

/-- Terminal case. No restriction is needed on how many signatures were
issued, or on external hash entries at already signed addresses. -/
theorem empty_reserve (z : Output M X n) (t : View M X n)
    (ht : Sound (model C d id) t) (hU : ∀ a, ¬pending t a) :
    win (leftGame C d (pure z) t) ≤ 1 / (n : ℝ) := by
  rcases z with ⟨m,c,r⟩
  cases hs : t.S (m,c) with
  | none =>
    have hh : t.H (m,c) = none := by
      cases h : t.H (m,c) with
      | none => rfl
      | some e => exact (hU _ ⟨hs, by simp [h]⟩).elim
    refine (terminal_win C d (m,c,r) t [] ht).trans ?_
    simp only [rightGame, routed_pure, withLog_pure, targetEnd, exec_map,
      fresh_rev, Bool.not_false, Bool.true_and]
    unfold execROM
    rw [verify_rom C d, show ((false,m),c) = label false (m,c) from rfl, verify_labelled,
      hh, Functor.map_map]
    change win (((model C d id).accept c · r) <$> answer none) ≤ _
    rw [← bind_pure_comp, win_answer]
    simp only [pick, win_pure]
    exact fresh_bound C d c r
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
    simp only [leftGame, withLog_pure, sourceEnd, exec_map]
    unfold execROM
    rw [verify_rom C d, verify_source]
    simp only [visible, hs, Option.some_or, answer, map_pure, hz,
      win_pure, Bool.false_eq_true, ite_false]
    positivity

#print axioms challenge_unique
#print axioms fresh_bound
#print axioms empty_reserve
end
end ProjectB.TerminalLoss
