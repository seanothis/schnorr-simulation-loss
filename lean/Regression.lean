import Transfer

/-! Boundary cases tested independently of the final bound. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Regression
open CacheReview
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

omit [DecidableEq X] in
theorem no_hash (s : ℕ) : penalty C s 0 = 0 := by
  have zero (k : ℕ) : cost k n s 0 = 0 := by
    induction s with
    | zero => rfl
    | succ s ih => simp [cost, ih]
  simp [penalty, zero]

omit [DecidableEq X] in
theorem no_sign (h : ℕ) : penalty C 0 h = 0 := by
  simp [penalty, cost]

/-- With no prior queries both verifiers sample the same fresh challenge law. -/
theorem unseen (z : Output M X n) :
    leftGame C d (pure z) empty = rightGame C d (pure z) empty [] := by
  rcases z with ⟨m,c,r⟩
  simp only [leftGame, rightGame, routed_pure, withLog_pure, sourceEnd, targetEnd, exec_map,
    fresh_rev, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, verify_rom C d, verify_source]
  rw [show ((false,m),c) = label false (m,c) from rfl, verify_labelled]
  simp [empty, visible, logView]

private lemma pick_zero {D : Type} [Fintype D] [Nonempty D] (v : Option D) :
    pick v (fun _ => 0) = 0 := by cases v <;> simp [pick, mean_const]

theorem replay (t : View M X n) (m : M) (c : X × X) (r : ZMod n)
    (hp : ((m,c),r) ∈ t.L) : win (leftGame C d (pure (m,c,r)) t) = 0 := by
  have hl := (log_exact_rev t.L (m,c) r).mpr hp
  simp only at hl
  simp only [leftGame, withLog_pure, sourceEnd, exec_map, hl, Bool.not_true, Bool.false_and]
  unfold execROM
  rw [verify_rom C d, verify_source, Functor.map_map, ← bind_pure_comp, win_answer]
  simp only [win_pure, Bool.false_eq_true, ite_false, pick_zero]

/-- Ask twice on the same message and output the earlier result, even if the
second signature differs. -/
def twice (n : ℕ) (X : Type) (m : M) : Prog M X n (Output M X n) :=
  liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= fun v =>
  liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= fun _ =>
    pure (m,v)

omit [Fact n.Prime] [DecidableEq X] [DecidableEq M] in
theorem twice_budget [Nonempty X] (m : M) :
    FiatShamir.signHashQueryBound M (twice n X m) 2 0 ∧
    ¬ FiatShamir.signHashQueryBound M (twice n X m) 1 0 := by
  simp [twice, FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff]

theorem twice_replay (m : M) (t : View M X n) :
    win (leftGame C d (twice n X m) t) = 0 := by
  unfold twice
  simp_rw [left_sign]
  have hr (c c' : X × X) (e r e' r' : ZMod n) :
      win (leftGame C d (pure (m,c,r))
        (recordSign (recordSign t (m,c) e r) (m,c') e' r')) = 0 :=
    replay C d _ m c r (by simp [recordSign])
  simp only [hr, pick_zero, mean_const]

#print axioms no_sign
#print axioms no_hash
#print axioms unseen
#print axioms replay
#print axioms twice_budget
#print axioms twice_replay
end
end ProjectB.Regression
