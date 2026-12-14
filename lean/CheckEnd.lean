import Handoff

/-! A final test with a fresh false-labelled hash.
When two replies agree, the accepted challenge is uniquely determined.
On disagreement, the altered public-key coordinate always fails verification. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

def testOut (m : M) (bad : X → X) (q r : (X × X) × ZMod n) : Output M X n :=
  if q = r then (m,q) else (m,(q.1.1,bad q.1.2),q.2)

theorem reply_inj (k : EvenNonce C) : Function.Injective ((model C d id).reply k) := by
  have hd : d.1 ≠ 0 := fun h => d.2.1 (by rw [h, map_zero])
  intro e e' he
  change k.1 + e * d.1 = k.1 + e' * d.1 at he
  exact mul_right_cancel₀ hd (add_left_cancel he)

private theorem fresh_win (m : M) (c : X × X) (s : ZMod n)
    (t : View M X n) (l : Addresses M X) (ht : ∀ a, t.H a = none) :
    win (rightGame C d (pure (m,c,s)) t l) =
      mean (fun z => if (model C d id).accept c z s then 1 else 0) := by
  simp only [rightGame, routed_pure, withLog_pure, targetEnd, exec_map,
    fresh_rev, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, show ((false,m),c) = label false (m,c) from rfl, verify_labelled,
    ht, Functor.map_map]
  change win (((model C d id).accept c · s) <$> answer none) = _
  rw [← bind_pure_comp, win_answer]
  simp only [pick, win_pure]

theorem test_end (m : M) (bad : X → X) (hb : ∀ y, bad y ≠ y)
    (k : EvenNonce C) (e : ZMod n) (r : (X × X) × ZMod n)
    (t : View M X n) (l : Addresses M X) (ht : ∀ a, t.H a = none) :
    let q := ((model C d id).com k, (model C d id).reply k e)
    win (rightGame C d (pure (testOut m bad q r)) t l) =
      if q = r then (1:ℝ) / n else 0 := by
  let P := model C d id
  let q := (P.com k,P.reply k e)
  change win (rightGame C d (pure (testOut m bad q r)) t l) = _
  unfold testOut
  by_cases heq : q = r
  · rw [ite_eq_left heq, ite_eq_left heq, fresh_win C d m q.1 q.2 t l ht]
    have ha (z : ZMod n) : P.accept q.1 z q.2 = true ↔ z = e := by
      constructor
      · intro hz
        exact reply_inj C d k (P.unique _ _ _ _ (P.correct k z) hz)
      · rintro rfl
        exact P.correct k _
    change mean (fun z => if P.accept q.1 z q.2 then 1 else 0) = _
    simp [mean, ha, ZMod.card]
  · rw [ite_eq_right heq, ite_eq_right heq, fresh_win C d m _ _ t l ht]
    have ha (z : ZMod n) : (model C d id).accept (q.1.1,bad q.1.2) z q.2 = false :=
      sigma_verify_wrong_key C (P := publicKey C d) (r := q.1.1) (hb q.1.2) z q.2
    simp only [ha, Bool.false_eq_true, ite_false, mean_const]

#print axioms reply_inj
#print axioms test_end
end
end ProjectB.RepeatCost
