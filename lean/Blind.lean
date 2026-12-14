import Sharp

/-! A strong counterexample without changing messages.
The output on equal replies uses a different commitment with response
corresponding to a guessed zero challenge. The caller ignores the public
statement and reads its coordinate from the first signature. We adapt
the signed-query expansions of CheckRepeat to this fresh terminal test. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Blind
open CacheReview RepeatCost Sharp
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
    (next : X → EvenNonce C) (hn : ∀ y, C.x (C.mulG (next y).1) ≠ y)

/-- No secret is needed. The supplied selector uses two distinct
normalised nonce indices. An incorrect key coordinate forces rejection. -/
def candidate (q r : (X × X) × ZMod n) : Output M X n :=
  if q = r then
    let j := next q.1.1
    (m,(C.x (C.mulG j.1),q.1.2),j.1)
  else (m,(q.1.1,bad q.1.2),q.2)

omit [DecidableEq M] in
private lemma swap (k : EvenNonce C) (e : ZMod n) :
    let P := model C d id
    let q := (P.com k,P.reply k e)
    let j := next q.1.1
    candidate C m bad next q q = (m,P.com j,P.reply j 0) := by
  simp [candidate, model]

include hn in
private lemma other (k : EvenNonce C) :
    let P := model C d id
    P.com (next (P.com k).1) ≠ P.com k :=
  fun eq => hn _ (congrArg Prod.fst eq)

def trial : Prog M X n (Output M X n) :=
  liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= fun q =>
  liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= fun r =>
  pure (candidate C m bad next q r)

omit [DecidableEq M] [DecidableEq E] in
lemma budget : FiatShamir.signHashQueryBound M (trial C m bad next) 2 0 := by
  simp [trial, FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff]

include hb in
private theorem fresh_end (k : EvenNonce C) (e : ZMod n) (r : (X × X) × ZMod n)
    (t : View M X n) (l : Addresses M X) (ht : ∀ a, t.H a = none) :
    let q := ((model C d id).com k, (model C d id).reply k e)
    win (rightGame C d (pure (candidate C m bad next q r)) t l) =
      if q = r then (1:ℝ) / n else 0 := by
  let P := model C d id
  let q := (P.com k,P.reply k e)
  change win (rightGame C d (pure (candidate C m bad next q r)) t l) = _
  by_cases he : q = r
  · subst r
    rw [ite_eq_left rfl, swap C d m bad next k e]
    exact right_fresh C d m _ 0 _ _ (ht _)
  · rw [ite_eq_right he, candidate, ite_eq_right he]
    exact right_wrong C d m _ _ _ _ (hb q.1.2)

include hb in
private lemma test_pair (k : EvenNonce C) (e : ZMod n) (j : EvenNonce C) (v : ZMod n)
    (t : View M X n) (l : Addresses M X) (ht : ∀ a, t.H a = none) :
    win (rightGame C d (pure (candidate C m bad next
       ((model C d id).com k,(model C d id).reply k e)
       ((model C d id).com j,(model C d id).reply j v))) t l) =
      if j = k then (if v = e then (1:ℝ) / n else 0) else 0 := by
  rw [fresh_end C d m bad hb next k e _ t l ht]
  by_cases hj : j = k
  · subst j
    simp [Prod.mk.injEq, (reply_inj C d k).eq_iff, eq_comm]
  · have ne : (model C d id).com k ≠ (model C d id).com j :=
      fun h => hj ((model C d id).inj h.symm)
    simp [hj, ne]

include hb in
theorem labelled_key :
    win (rightGame C d (trial C m bad next) empty []) =
      (1:ℝ) / n / Fintype.card (EvenNonce C) := by
  unfold trial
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
    rw [test_pair C d m bad hb next k e k e _ _ (fun _ => rfl)]
    simp
  · rw [ite_eq_right hj]
    refine flat_pick ?_
    intro v
    rw [test_pair C d m bad hb next k e j v _ _ (fun _ => rfl), ite_eq_right hj]

include hb in
theorem raw_key :
    score C d (routed (trial C m bad next) []) empty [] false =
      (1:ℝ) / n / n / Fintype.card (EvenNonce C) := by
  unfold trial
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
      test_pair C d m bad hb next k e k v _ _ (fun _ => rfl), ite_eq_left rfl]
  · rw [ite_eq_right hj]
    refine flat ?_
    intro v
    dsimp only
    rw [routed_pure, score_terminal C d _ _ _ _ (by simp [onlyTrue]) [],
      test_pair C d m bad hb next k e j v _ _ (fun _ => rfl), ite_eq_right hj]


include hb hn in
theorem strong_key :
    win (leftGame C d (trial C m bad next) empty) =
      (1:ℝ) / n / Fintype.card (EvenNonce C) := by
  unfold trial
  rw [left_sign]
  refine flat ?_
  intro k
  refine flat_pick ?_
  intro e
  rw [left_sign]
  refine spike k ?_
  intro j
  by_cases hj : j = k
  · subst j
    simp only [visible, recordSign, Function.update_self, Option.some_or, pick, ite_true]
    rw [swap C d m bad next k e]
    have ne := other C d next hn k
    apply left_fresh C d m _ 0
    · simp [ne, empty, Function.update]
    · rfl
    · simp [ne, empty]
  · rw [ite_eq_right hj]
    refine flat_pick ?_
    intro v
    have ne : (model C d id).com k ≠ (model C d id).com j :=
      fun h => hj ((model C d id).inj h.symm)
    rw [candidate, ite_eq_right (fun eq => ne (congrArg Prod.fst eq))]
    exact left_wrong C d m _ _ _ (hb _)

def caller : Caller C M where
  main _ := trial C m bad next

private lemma scalar_lt (n K : ℕ) [Fact n.Prime] (hK : 0 < K) :
    (1:ℝ) / n / n / K < 1 / n / K := by
  have hnn : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  exact div_lt_div_of_pos_right (div_lt_self (by positivity) hnn) (by positivity)

/-- Two signatures on one message suffice. Both experiments receive
the same caller, with structural budgets checked at every statement. -/
theorem separation (m : M) (hK : 2 ≤ Fintype.card (EvenNonce C)) :
    ∃ A : Caller C M, Bounded C A 2 0 ∧
      strong C A = (1:ℝ) / n / Fintype.card (EvenNonce C) ∧
      simulated C A = strong C A ∧
      win (simGame C A) = (1:ℝ) / n / n / Fintype.card (EvenNonce C) ∧
      win (simGame C A) < strong C A := by
  obtain ⟨i,j,hij⟩ := nonce_pair C hK
  obtain ⟨bad,hb⟩ := wrong_map C hK
  let next := fun x => if x = C.x (C.mulG i.1) then j else i
  have hn : ∀ y, C.x (C.mulG (next y).1) ≠ y := by
    intro y
    by_cases h : y = C.x (C.mulG i.1)
    · subst y
      simp only [next, ite_true]
      exact fun he => hij (Subtype.ext (C.mulG_injective (C.eq_of_x_eq i.2.1 j.2.1
        he.symm (i.2.2.trans j.2.2.symm))))
    · simpa only [next, ite_eq_right h] using Ne.symm h
  let A := caller C m bad next
  have hx : strong C A = (1:ℝ) / n / Fintype.card (EvenNonce C) := by
    rw [strong, left_keys]
    change win (do let d ← $ᵗ (EvenNonce C)
                   leftGame C d (trial C m bad next) empty) = _
    rw [win_uniform, ← mean]
    exact flat (fun d => strong_key C d m bad hb next hn)
  have hy : simulated C A = (1:ℝ) / n / Fintype.card (EvenNonce C) := by
    rw [simulated, exact_sim]
    exact flat (fun d => labelled_key C d m bad hb next)
  have hr : win (simGame C A) = (1:ℝ) / n / n / Fintype.card (EvenNonce C) := by
    change win (experiment C (adapt (scheme C (Bool × M)) A)) = _
    rw [score_initial]
    exact flat (fun d => raw_key C d m bad hb next)
  refine ⟨A, fun _ => budget C m bad next, hx, hy.trans hx.symm, hr, ?_⟩
  rw [hx, hr]
  exact scalar_lt n _ Fintype.card_pos

#print axioms budget
#print axioms strong_key
#print axioms labelled_key
#print axioms raw_key
#print axioms separation

end
end ProjectB.Blind
