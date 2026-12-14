import Best

/-! Supplemental checks against the pinned VCVio solver.
The direct calculation of the probability of a successful contextual fork
for a certainty-winning one-hash caller remains a paper argument. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp FiatShamir
open scoped ENNReal

namespace ProjectB.SolverCheck
open ProjectB.Sharp ProjectB.Impact
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

local instance replayChalUniform : UniformAnswerMeasure (Unit →ₒ ZMod n) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- The actual failed-fork branch samples from all n scalars. -/
theorem fallback (T : Type) (d : ZMod n) :
    Pr{let z ← nmaForkExtractBranch (sigma C) T none}[z = d] = (n:ℝ≥0∞)⁻¹ := by
  rw [nmaForkExtractBranch, (evalDistEq_liftComp_uniform _).prEvent_eq,
    SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]

/-- At strong success one the optimal conventional score is exactly 1/2 - 1/n. -/
theorem score_at_one (A : Caller C M) (s : ℕ) (hq : Bounded C A s 1)
    (hx : strong C A = 1) :
    IsGreatest {z : ℝ≥0∞ | ∃ w : ℝ, 0 < w ∧ forkScore n 1 (certified C A s 1 w) = z}
      (1 / (1 + 1 : ℝ≥0∞) - (n:ℝ≥0∞)⁻¹) := by
  have hb : base C A s 1 ≤ 1 := by
    rw [base_real, hx, ENNReal.ofReal_le_one]
    have hZ : 0 ≤ value (Fintype.card (EvenNonce C)) n s 1 1 := by
      simpa using value_stop (Fintype.card (EvenNonce C)) n s 1 1
    exact sub_le_self _ hZ
  have h := best_weight C A s 1 hq Fintype.card_pos
  simp only [choiceWeight, ↓reduceIte, one_exact, hx, sub_self, zero_div, sub_zero,
    ENNReal.ofReal_one, max_eq_right hb] at h
  simpa only [forkScore, Nat.cast_one, one_mul] using h

/-- Exact contextual fork from the pinned key-recovery experiment,
conditional on the public statement. -/
def attempt (B : SignatureAlg.ManagedRoNmaAdversary (inROM (sigma C) (keyGen C) M))
    (h : ℕ) (pk : Stmt C) :=
  contextFork (Fork.runTrace (sigma C) (keyGen C) M B pk)
    (nmaForkBudget h) (Sum.inr ()) (Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h)

/-- Verification at a classified slot ties the live log to the stored
challenge. This uses the pinned trace invariants in Sigma/Fork.lean. -/
private theorem slot
    (B : SignatureAlg.ManagedRoNmaAdversary (inROM (sigma C) (keyGen C) M))
    (h : ℕ) (pk : Stmt C) (x : Fork.Trace (X × X) (ZMod n) (ZMod n) M)
    (l : QueryLog (Fork.wrappedSpec (ZMod n)))
    (hs : (x,l) ∈ support (replayFirstRun (Fork.runTrace (sigma C) (keyGen C) M B pk)))
    (i : Fin (h+1)) (hi : Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h x = some i) :
    ∃ e : ZMod n, QueryLog.getQueryValue? l (Sum.inr ()) i = some e ∧
      x.roCache x.target = some e ∧ (sigma C).verify pk x.target.2 e x.forgery.2.2 = true := by
  obtain ⟨len, addr⟩ := List.getElem?_eq_some_iff.mp
    (Fork.forkPoint_getElem?_eq_some_target M hi)
  obtain ⟨e, ce, le⟩ := Fork.runTrace_cache_outer_lockstep
    (sigma C) (keyGen C) M B pk hs i len
  rw [addr] at ce
  obtain ⟨a, ca, ok⟩ := Fork.exists_cached_verify_of_runTrace_verified
    (sigma C) (keyGen C) M B pk hs (Fork.verified_of_forkPoint_eq_some M hi)
  exact ⟨e,le,ce,(Option.some.inj (ca.symm.trans ce)) ▸ ok⟩

/-- Every accepting contextual fork induces certain key recovery.
The prefix lemmas and extraction rule are from pinned VCVio and Taproot. -/
theorem accepted
    (B : SignatureAlg.ManagedRoNmaAdversary (inROM (sigma C) (keyGen C) M))
    (h : ℕ) (pk : Stmt C) (d : ZMod n) (hd : C.mulG d = pk.1)
    (x y : Fork.Trace (X × X) (ZMod n) (ZMod n) M)
    (hs : some (x,y) ∈ support (attempt C B h pk)) :
    Pr{let z ← nmaForkExtractBranch (sigma C) M (some (x,y))}[z = d] = 1 := by
  let main := Fork.runTrace (sigma C) (keyGen C) M B pk
  obtain ⟨l,r,i,hi,hj,hl,hr,hdiff⟩ := contextFork_propertyTransfer main (nmaForkBudget h)
    (Sum.inr ()) (Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h)
    (fun z k => (z,k) ∈ support (replayFirstRun main)) (fun hz => hz) hs
  obtain ⟨a,la,ca,va⟩ := slot C B h pk x l hl i hi
  obtain ⟨b,rb,cb,vb⟩ := slot C B h pk y r hr i hj
  have hn : a ≠ b := fun he => hdiff (by rw [la,rb,he])
  have hc : x.forgery.2.1 = y.forgery.2.1 := congrArg Prod.snd
    (Fork.runTrace_target_eq_of_mem_contextFork (sigma C) (keyGen C) M B h pk x y i hs hi hj)
  simp only [Fork.Trace.target] at ca cb va vb
  rw [hc] at va
  have branch : nmaForkExtractBranch (sigma C) M (some (x,y)) =
      liftComp ((sigma C).extract a x.forgery.2.2 b y.forgery.2.2)
        (Fork.wrappedSpec (ZMod n)) := by
    simp only [nmaForkExtractBranch, ca, cb, dite_eq_left hc, dite_eq_left hn]
  rw [branch]
  refine prEvent_eq_one_of_forall_mem_support _ _ fun w hw => ?_
  rw [support_liftComp] at hw
  have ok := SigmaProtocol.extract_sound_of_speciallySoundAt (sigma C)
    (sigma_speciallySound C pk) hn va vb hw
  exact C.mulG_injective ((of_decide_eq_true ok).trans hd.symm)

/-- Exact reduction probability conditional on the public statement.
No estimate of contextual fork success is used in this identity. -/
theorem per_key
    (B : SignatureAlg.ManagedRoNmaAdversary (inROM (sigma C) (keyGen C) M))
    (h : ℕ) (pk : Stmt C) (d : ZMod n) (hd : C.mulG d = pk.1) :
    let G := Pr{let r ← attempt C B h pk}[r.isSome]
    Pr{let z ← nmaReduction (sigma C) (keyGen C) M B h pk}[z = d] =
      G + (1 - G) * (n:ℝ≥0∞)⁻¹ := by
  let op := attempt C B h pk
  let f := nmaForkExtractBranch (sigma C) M
  let goal := fun z => z = d
  let Trace := Fork.Trace (X × X) (ZMod n) (ZMod n) M
  let p := fun r : Option (Trace × Trace) => r.isSome = true
  let g := fun r => if p r then pure d else f none
  have equ : ∀ r ∈ support op, Pr{let z ← f r}[goal z] = Pr{let z ← g r}[goal z] := by
    rintro (_|⟨x,y⟩) hs
    · rfl
    · change Pr{let z ← nmaForkExtractBranch (sigma C) M (some (x,y))}[z = d] =
        Pr{let z ← (pure d : OracleComp (Fork.wrappedSpec (ZMod n)) (ZMod n))}[z = d]
      rw [accepted C B h pk d hd x y hs]
      simp
  have equiv : Pr{let z ← op >>= f}[goal z] = Pr{let z ← op >>= g}[goal z] :=
    le_antisymm (prEvent_bind_mono_of_forall_le_of_support op f g goal goal
      fun r hs => (equ r hs).le) (prEvent_bind_mono_of_forall_le_of_support op g f goal goal
      fun r hs => (equ r hs).ge)
  have hc : Pr{let r ← op}[¬p r] = 1 - Pr{let r ← op}[p r] := by
    have e := prEvent_add_prEvent_not op p
    rw [MeasureTheory.measure_univ] at e
    rw [← e, ENNReal.add_sub_cancel_left (prEvent_ne_top _)]
  rw [nmaReduction, (Fork.simulateQ_uniformImpl_evalDistEq _).prEvent_eq]
  change Pr{let z ← op >>= f}[goal z] = _
  rw [equiv]
  unfold g
  have hyes : Pr{let z ← (pure d : OracleComp (Fork.wrappedSpec (ZMod n)) (ZMod n))}[goal z] = 1 := by
    simp [goal]
  rw [prEvent_bind_ite, hc, hyes, mul_one]
  unfold f goal
  rw [fallback]

/-- Average contextual-fork acceptance on uniform normalised keys. -/
def forkMass
    (B : SignatureAlg.ManagedRoNmaAdversary (inROM (sigma C) (keyGen C) M))
    (h : ℕ) : ℝ :=
  (∑ d : EvenNonce C,
    (Pr{let r ← attempt C B h (publicKey C d)}[r.isSome]).toReal) /
      Fintype.card (EvenNonce C)

/-- The pinned solver's overall success is affine in contextual-fork acceptance. -/
theorem solver_identity
    (B : SignatureAlg.ManagedRoNmaAdversary (inROM (sigma C) (keyGen C) M))
    (h : ℕ) :
    win (dlogExperiment C (dlogOfKeyRecovery C
      (nmaReduction (sigma C) (keyGen C) M B h))) =
    1/(n:ℝ) + (1 - 1/(n:ℝ)) * forkMass C B h := by
  let R := nmaReduction (sigma C) (keyGen C) M B h
  let G := fun d : EvenNonce C => (Pr{let r ← attempt C B h (publicKey C d)}[r.isSome]).toReal
  let k := (Fintype.card (EvenNonce C) : ℝ)
  let f := fun pk : Stmt C => do
    let w ← R pk
    pure (decide (C.mulG w = pk.1))
  have eq (d : EvenNonce C) :
      win (f (publicKey C d)) = 1/(n:ℝ) + (1-1/(n:ℝ))*G d := by
    have e : win (f (publicKey C d)) = (Pr{let z ← R (publicKey C d)}[z = d.1]).toReal := by
      simp only [f, win, bind_pure_comp, prEvent_map, decide_eq_true_eq,
        publicKey, C.mulG_injective.eq_iff]
    rw [e]
    unfold R
    rw [per_key C B h (publicKey C d) d.1 rfl]
    rw [ENNReal.toReal_add (prEvent_ne_top _) (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : n.Prime).ne_zero))), ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le (prEvent_le_one _) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    unfold G
    ring
  rw [← hardRelationExperiment_eq_dlog]
  change win ((keyGen C).gen >>= fun t => f t.1) = _
  rw [win_congr ((key_law C).bind_left (fun t => f t.1))]
  simp only [bind_assoc, pure_bind]
  rw [win_uniform]
  change (∑ d : EvenNonce C, win (f (publicKey C d))) / k =
    1/(n:ℝ) + (1-1/(n:ℝ)) * ((∑ d : EvenNonce C, G d) / k)
  simp_rw [eq]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_sum]
  have hk : k ≠ 0 := by unfold k; positivity
  change (k * _ + _) / k = _
  field_simp

/-- For the exact named reduction, the probability of an accepting context
fork is the only external premise beyond the one-hash hypotheses. This
premise is obtained by the paper's prefix argument, not assumed in the
unconditional solver identity. -/
theorem one_hash_of_mass (A : Caller C M) (s : ℕ) (hq : Bounded C A s 1)
    (hx : strong C A = 1)
    (hmass : forkMass C (cmaToNmaAdv (sigma C) (keyGen C) (Bool × M)
      (simTranscript C) (RepeatCost.memoAdapt (scheme C (Bool × M)) A)) 1 = 1 - 1/(n:ℝ)) :
    let B := RepeatCost.memoAdapt (scheme C (Bool × M)) A
    win (dlogExperiment C (dlogOfKeyRecovery C
      (cmaReduction (sigma C) (keyGen C) (Bool × M) (simTranscript C) B 1))) =
        1 - 1/(n:ℝ) + 1/(n:ℝ)^2 ∧
    IsGreatest {z : ℝ≥0∞ | ∃ w : ℝ, 0 < w ∧ forkScore n 1 (certified C A s 1 w) = z}
      (1 / (1 + 1 : ℝ≥0∞) - (n:ℝ≥0∞)⁻¹) := by
  refine ⟨?_,score_at_one C A s hq hx⟩
  unfold cmaReduction
  rw [solver_identity, hmass]
  ring

#print axioms fallback
#print axioms score_at_one
#print axioms accepted
#print axioms per_key
#print axioms solver_identity
#print axioms one_hash_of_mass
end
end ProjectB.SolverCheck
