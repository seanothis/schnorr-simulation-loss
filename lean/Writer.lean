import CacheReview

/-! Exact computation identities for VCVio's writer semantics. The prior
log is chronological. Signing appends one pair, ambient queries append none. -/

open OracleSpec OracleComp

namespace ProjectB

variable {ι M PK SK S α β γ : Type} {spec : OracleSpec ι}
    (alg : SignatureAlg (OracleComp spec) M PK SK S) (pk : PK) (sk : SK)

/-- Run the actual signed computation, passing the full chronological trace
to the final continuation. -/
def withLog (x : OracleComp (spec + (M →ₒ S)) α) (prior : (M →ₒ S).QueryLog)
    (k : α → (M →ₒ S).QueryLog → OracleComp spec β) : OracleComp spec β :=
  alg.runWithSigningOracle pk sk x >>= fun z => k z.1 (prior ++ z.2)

theorem withLog_nil (x : OracleComp (spec + (M →ₒ S)) α)
    (k : α → (M →ₒ S).QueryLog → OracleComp spec β) :
    withLog alg pk sk x [] k =
      (alg.runWithSigningOracle pk sk x >>= fun z => k z.1 z.2) := by
  simp [withLog]

theorem withLog_pure (a : α) (prior : (M →ₒ S).QueryLog)
    (k : α → (M →ₒ S).QueryLog → OracleComp spec β) :
    withLog alg pk sk (pure a) prior k = k a prior := by
  simp [withLog, SignatureAlg.runWithSigningOracle]

theorem withLog_map (g : γ → α) (x : OracleComp (spec + (M →ₒ S)) γ)
    (prior : (M →ₒ S).QueryLog) (k : α → (M →ₒ S).QueryLog → OracleComp spec β) :
    withLog alg pk sk (g <$> x) prior k =
      withLog alg pk sk x prior (fun a l => k (g a) l) := by
  simp [withLog, SignatureAlg.runWithSigningOracle]

theorem withLog_ambient (i : ι) (f : spec.Range i → OracleComp (spec + (M →ₒ S)) α)
    (prior : (M →ₒ S).QueryLog) (k : α → (M →ₒ S).QueryLog → OracleComp spec β) :
    withLog alg pk sk (liftM ((spec + (M →ₒ S)).query (.inl i)) >>= f) prior k =
      (liftM (spec.query i) >>= fun v => withLog alg pk sk (f v) prior k) := by
  unfold withLog SignatureAlg.runWithSigningOracle
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_query_bind_left]
  simp [QueryImpl.id'_apply, WriterT.run_liftM, List.empty_eq]

theorem withLog_sign (m : M) (f : S → OracleComp (spec + (M →ₒ S)) α)
    (prior : (M →ₒ S).QueryLog) (k : α → (M →ₒ S).QueryLog → OracleComp spec β) :
    withLog alg pk sk (liftM ((spec + (M →ₒ S)).query (.inr m)) >>= f) prior k =
      (alg.sign pk sk m >>= fun r => withLog alg pk sk (f r) (prior ++ [⟨m,r⟩]) k) := by
  unfold withLog SignatureAlg.runWithSigningOracle
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_query_bind_right]
  simp only [WriterT.run_bind', SignatureAlg.signingOracle]
  rw [QueryImpl.run_withLogging_apply]
  simp [List.append_assoc]

open TwoLabels CacheReview

section logLaws
variable {C R : Type}

/-- A returned pair is consed in the finite interpreter and appended in VCVio. -/
theorem logView_cons_rev (l : Returned M C R) (a : M × C) (r : R) :
    (logView ((a,r) :: l)).reverse = (logView l).reverse ++ [⟨a.1,a.2,r⟩] := by
  simp [logView]

theorem taggedLog_cons_rev (l : Returned M C R) (a : M × C) (r : R) :
    (taggedLog ((a,r) :: l)).reverse = (taggedLog l).reverse ++ [⟨(true,a.1),a.2,r⟩] := by
  simp [taggedLog]

theorem log_exact_rev [DecidableEq M] [DecidableEq C] [DecidableEq R]
    (l : Returned M C R) (a : M × C) (r : R) :
    SignatureAlg.signingLogContains (logView l).reverse a.1 (a.2,r) = true ↔ (a,r) ∈ l := by
  rw [← log_exact l a r]
  simp [SignatureAlg.signingLogContains]

theorem fresh_rev [DecidableEq M] (l : Returned M C R) (m : M) :
    QueryLog.wasQueried (spec := (Bool × M →ₒ C × R)) (taggedLog l).reverse (false,m) = false := by
  have hf := fresh l m
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst] at hf ⊢
  simpa only [decide_eq_false_iff_not, List.map_reverse, List.mem_reverse] using hf

end logLaws

#print axioms logView_cons_rev
#print axioms taggedLog_cons_rev
#print axioms log_exact_rev
#print axioms fresh_rev
#print axioms withLog_nil
#print axioms withLog_pure
#print axioms withLog_map
#print axioms withLog_ambient
#print axioms withLog_sign

end ProjectB
