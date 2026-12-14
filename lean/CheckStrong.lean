import CheckRepeat

/-! The two-signature diagnostic has zero actual strong advantage. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)
    (m : M) (bad : X → X) (hb : ∀ y, bad y ≠ y)

include hb in
private theorem test_strong_end (k : EvenNonce C) (e : ZMod n) (r : (X × X) × ZMod n)
    (t : View M X n)
    (hp : ((m,(model C d id).com k),(model C d id).reply k e) ∈ t.L) :
    win (leftGame C d (pure (testOut m bad
      ((model C d id).com k,(model C d id).reply k e) r)) t) = 0 := by
  let P := model C d id
  let q := (P.com k,P.reply k e)
  change win (leftGame C d (pure (testOut m bad q r)) t) = 0
  have pick_zero (v : Option (ZMod n)) : pick v (fun _ => 0) = 0 := by
    cases v <;> simp [pick, mean_const]
  unfold testOut
  by_cases he : q = r
  · rw [ite_eq_left he]
    have hl := (log_exact_rev t.L (m,q.1) q.2).mpr hp
    simp only at hl
    change win (leftGame C d (pure (m,q.1,q.2)) t) = 0
    simp only [leftGame, withLog_pure, sourceEnd, exec_map, hl, Bool.not_true, Bool.false_and]
    unfold execROM
    rw [verify_rom C d, verify_source, Functor.map_map, ← bind_pure_comp, win_answer]
    simp only [win_pure, Bool.false_eq_true, ite_false, pick_zero]
  · rw [ite_eq_right he]
    have ha (z : ZMod n) : (model C d id).accept (q.1.1,bad q.1.2) z q.2 = false :=
      sigma_verify_wrong_key C (P := publicKey C d) (r := q.1.1) (hb q.1.2) z q.2
    simp only [leftGame, withLog_pure, sourceEnd, exec_map]
    unfold execROM
    rw [verify_rom C d, verify_source, Functor.map_map, ← bind_pure_comp, win_answer]
    simp only [ha, Bool.and_false, win_pure, Bool.false_eq_true, ite_false, pick_zero]

include hb in
theorem test_strong_key (t : View M X n) :
    win (leftGame C d (twiceTest n m bad) t) = 0 := by
  unfold twiceTest
  simp_rw [left_sign]
  have hr (k j : EvenNonce C) (e v : ZMod n) :
      let P := model C d id
      win (leftGame C d (pure (testOut m bad (P.com k,P.reply k e) (P.com j,P.reply j v)))
        (recordSign (recordSign t (m,P.com k) e (P.reply k e)) (m,P.com j) v (P.reply j v))) = 0 :=
    test_strong_end C d m bad hb k e _ _ (by simp [recordSign])
  have pick_zero (v : Option (ZMod n)) : pick v (fun _ => 0) = 0 := by
    cases v <;> simp [pick, mean_const]
  simp only [hr, pick_zero, mean_const]

include hb in
theorem test_strong_zero :
    SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) (testCaller C m bad) = 0 := by
  rw [left_keys]
  apply (ENNReal.toReal_eq_toReal_iff' (prEvent_ne_top _) ENNReal.zero_ne_top).mp
  change win (do let d ← $ᵗ (EvenNonce C)
                 leftGame C d (twiceTest n m bad) empty) = ENNReal.toReal 0
  rw [win_uniform]
  simp only [fun k => test_strong_key C k m bad hb, Finset.sum_const_zero, zero_div, ENNReal.toReal_zero]

#check test_strong_zero
#print axioms test_strong_key
#print axioms test_strong_zero
end
end ProjectB.RepeatCost
