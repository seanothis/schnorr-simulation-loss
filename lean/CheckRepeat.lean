import Simulator
import CheckEnd

/-! A negative control on the original adapter. Query twice on one message.
If the signatures agree, replay the first. Otherwise output a candidate
with a mismatched public-key coordinate. Neither case can be a strong forgery.
The labelled experiment nevertheless distinguishes the two handlers. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section

private lemma flat {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {a : ℝ}
    (h : ∀ i, f i = a) : mean f = a :=
  (congrArg mean (funext h)).trans (mean_const _)

private lemma flat_pick {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ}
    {a : ℝ} {opt : Option I} (h : ∀ i, f i = a) : pick opt f = a := by
  cases opt with
  | none => exact flat h
  | some i => exact h i

private lemma spike {I : Type} [Fintype I] [DecidableEq I] (i : I) {f : I → ℝ} {a : ℝ}
    (h : ∀ j, f j = if j = i then a else 0) : mean f = a / Fintype.card I := by
  simp [mean,h]

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)
    (m : M) (bad : X → X) (hb : ∀ y, bad y ≠ y)

def twiceTest (n : ℕ) (m : M) (bad : X → X) : Prog M X n (Output M X n) :=
  liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= fun q =>
  liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= fun r =>
  pure (testOut m bad q r)

omit [Fact n.Prime] [DecidableEq M] in
lemma twice_budget : FiatShamir.signHashQueryBound M (twiceTest n m bad) 2 0 := by
  simp [twiceTest, FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff]

include hb in
private lemma test_pair (k : EvenNonce C) (e : ZMod n) (j : EvenNonce C) (v : ZMod n)
    (t : View M X n) (l : Addresses M X) (ht : ∀ a, t.H a = none) :
    win (rightGame C d (pure (testOut m bad
       ((model C d id).com k,(model C d id).reply k e)
       ((model C d id).com j,(model C d id).reply j v))) t l) =
      if j = k then (if v = e then (1:ℝ) / n else 0) else 0 := by
  rw [test_end C d m bad hb k e _ t l ht]
  by_cases hj : j = k
  · subst j
    simp [Prod.mk.injEq, (reply_inj C d k).eq_iff, eq_comm]
  · have ne : (model C d id).com k ≠ (model C d id).com j :=
      fun h => hj ((model C d id).inj h.symm)
    simp [hj, ne]

include hb in
theorem test_real :
    win (rightGame C d (twiceTest n m bad) empty []) =
      (1:ℝ) / n / Fintype.card (EvenNonce C) := by
  unfold twiceTest
  rw [right_sign]
  refine flat ?_
  intro k
  refine flat_pick ?_
  intro e
  rw [right_sign]
  refine spike k ?_
  intro j
  by_cases hj : j = k
  · subst j
    simp only [recordSign, Function.update_self, pick, ite_true]
    rw [test_pair C d m bad hb k e k e _ _ (fun _ => rfl)]
    simp
  · rw [ite_eq_right hj]
    refine flat_pick ?_
    intro v
    rw [test_pair C d m bad hb k e j v _ _ (fun _ => rfl), ite_eq_right hj]

include hb in
theorem test_sim :
    score C d (routed (twiceTest n m bad) []) empty [] false =
      (1:ℝ) / n / n / Fintype.card (EvenNonce C) := by
  unfold twiceTest
  rw [routed_sign, score_sign]
  refine flat ?_
  intro k
  refine flat ?_
  intro e
  dsimp only
  rw [routed_sign, score_sign]
  refine spike k ?_
  intro j
  by_cases hj : j = k
  · subst j
    rw [ite_eq_left rfl]
    have hc : (1:ℝ) / n / (n:ℝ) = 1 / n / (Fintype.card (ZMod n) : ℝ) := by rw [ZMod.card]
    rw [hc]
    refine spike e ?_
    intro v
    dsimp only
    rw [routed_pure, score_terminal C d _ _ _ _ (by simp [onlyTrue]) [],
      test_pair C d m bad hb k e k v _ _ (fun _ => rfl), ite_eq_left rfl]
  · rw [ite_eq_right hj]
    refine flat ?_
    intro v
    dsimp only
    rw [routed_pure, score_terminal C d _ _ _ _ (by simp [onlyTrue]) [],
      test_pair C d m bad hb k e j v _ _ (fun _ => rfl), ite_eq_right hj]

def testCaller : SignatureAlg.StrongUnforgeableAdversary (scheme C M) where
  main _ := twiceTest n m bad

include hb in
theorem repeat_separation :
    let A := testCaller C m bad
    win (simGame C A) < win (experiment C (memoAdapt (scheme C (Bool × M)) A)) := by
  let A := testCaller C m bad
  change win (experiment C (adapt (scheme C (Bool × M)) A)) <
    win (experiment C (memoAdapt (scheme C (Bool × M)) A))
  rw [score_initial, exact_sim]
  change mean (fun k : EvenNonce C => score C k (routed (twiceTest n m bad) []) empty [] false)
     < mean (fun k : EvenNonce C => win (rightGame C k (twiceTest n m bad) empty []))
  simp only [fun k => test_sim C k m bad hb, fun k => test_real C k m bad hb, mean_const]
  have hn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  exact div_lt_div_of_pos_right (div_lt_self (by positivity) hn) (by positivity)

/- Dropping the clean-history restriction for the unmodified adapter would
give a false inequality. The messages here can even have a singleton type. -/
include hb in
theorem unfiltered_fails :
    let A := testCaller C m bad
    win (simGame C A) <
      (SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) (Bool × M))
        (adapt (scheme C (Bool × M)) A)).toReal := by
  dsimp only
  rw [exact_advantage C (testCaller C m bad)]
  exact repeat_separation C m bad hb

#check test_real
#check test_sim
#check unfiltered_fails
#print axioms unfiltered_fails
#print axioms twice_budget
#print axioms test_real
#print axioms test_sim
#print axioms repeat_separation
end
end ProjectB.RepeatCost
