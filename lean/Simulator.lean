import Controls

/-!
Project B. Exact comparison with the pinned VCVio simulator.

Part I proves the original Project A SimGoal without adding hypotheses.
Part II proves an exact equality of success probabilities after the ordinary
adversary remembers the first response at each signed address. Both constructions
use the same underlying simulator, initial state and final verification game.

This file combines the new lemmas in dependency order. The three supplied
Project A modules, and all baseline TransferGoal files, remain unchanged.
-/

-- Honest
section
/-! Exact distribution of the pinned simulator on a generated statement.
The challenge in this identity is fresh. Cache updates are a separate step. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp

namespace ProjectB.RepeatCost
variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) (d : EvenNonce C)

theorem sim_law : simTranscript C (publicKey C d) =ᵈ (do
    let k ← $ᵗ (EvenNonce C)
    let e ← $ᵗ (ZMod n)
    pure ((model C d id).com k, e, (model C d id).reply k e)) := by
  refine (sigma_hvzk C (publicKey C d) d.1 (by simp)).symm.trans ?_
  unfold ChallengeVerifyProtocol.realTranscript
  refine ((commitment_law C d).bind_left _).trans ?_
  simp only [bind_assoc, pure_bind, sigma, model, id_eq]
  rfl

#print axioms sim_law
end ProjectB.RepeatCost
end

-- Public
section
/-! Public queries of the actual linked VCVio simulator. These identities
preserve the signing log and programming flag, including when it is set. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
open FiatShamir.Stateful
namespace ProjectB.RepeatCost
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

theorem sim_pk (M : Type) [DecidableEq M] :
    ((cmaSim M (X × X) (ZMod n) (keyGen C) (simTranscript C)) CmaQuery.pk).run
      (cmaInit M (X × X) (ZMod n) (Stmt C) (ZMod n)) =ᵈ (do
        let d ← $ᵗ (EvenNonce C)
        pure (publicKey C d, (([], ∅, some (publicKey C d,d.1)),false))) := by
  rw [← cmaReal_eq_cmaSim_of_not_costly M (X × X) (ZMod n) (sigma C) (keyGen C)
      (simTranscript C) CmaQuery.pk (fun h => h)]
  simp only [cmaReal, cmaInit, StateT.run_mk]
  refine ((key_law C).bind_left _).trans ?_
  simp only [bind_assoc, pure_bind]
  rfl

theorem sim_unif (j : ℕ) (s : CmaState M (X × X) (ZMod n) (Stmt C) (ZMod n)) :
    ((cmaSim M (X × X) (ZMod n) (keyGen C) (simTranscript C)) (CmaQuery.unif j)).run s =
      (fun v => (v,s)) <$> (unifSpec.query j : ProbComp (Fin (j+1))) := by
  rw [← cmaReal_eq_cmaSim_of_not_costly M (X × X) (ZMod n) (sigma C) (keyGen C)
      (simTranscript C) (CmaQuery.unif j) (fun h => h)]
  simp [cmaReal, cmaRealSourceFull]

theorem sim_ro (a : M × (X × X)) (l : List M)
    (q : (M × (X × X) →ₒ ZMod n).QueryCache) (kp : Option (Stmt C × ZMod n)) (b : Bool) :
    ((cmaSim M (X × X) (ZMod n) (keyGen C) (simTranscript C)) (CmaQuery.ro a)).run
      ((l,q,kp),b) =
      (fun z => (z.1, ((l,z.2,kp),b))) <$> CacheReview.ro a q := by
  rw [← cmaReal_eq_cmaSim_of_not_costly M (X × X) (ZMod n) (sigma C) (keyGen C)
      (simTranscript C) (CmaQuery.ro a) (fun h => h)]
  cases h : q a with
  | none =>
    simp [cmaReal, cmaRealSourceFull, h, CacheReview.ro, randomOracle, uniformSampleImpl]
  | some e =>
    simp [cmaReal, cmaRealSourceFull, h, CacheReview.ro, randomOracle]

#print axioms sim_pk
#print axioms sim_unif
#print axioms sim_ro
end
end ProjectB.RepeatCost
end

-- SimSign
section
/-! Exact single signing step for the linked VCVio simulator at a generated
key, including histories on which the programming flag is already set.
The linked-handler decomposition follows the strategy of VCVio's Stateful.Hops. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
open FiatShamir.Stateful
namespace ProjectB.RepeatCost
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

private lemma sim_draw {α : Type} (x : ProbComp α)
    (s : NmaState M (X × X) (ZMod n) (Stmt C) (ZMod n)) :
    (simulateQ (nma M (X × X) (ZMod n) (keyGen C))
      (liftM x : OracleComp (nmaSpec M (X × X) (ZMod n) (Stmt C)) α)).run s =
      (fun a => (a, s)) <$> x := by
  refine QueryImpl.Stateful.simulateQ_liftComp_run_of_query
    (nma M (X × X) (ZMod n) (keyGen C)) ?_ x s
  intro j st
  change id <$> ((fun a => (a, st)) <$> (liftM (unifSpec.query j) : ProbComp (Fin (j+1)))) = _
  rw [id_map]

theorem sim_sign (d : EvenNonce C) (m : M) (l : List M)
    (q : (M × (X × X) →ₒ ZMod n).QueryCache) (b : Bool) :
    ((cmaSim M (X × X) (ZMod n) (keyGen C) (simTranscript C)) (CmaQuery.sign m)).run
        ((l, q, some (publicKey C d,d.1)),b) =ᵈ
      (fun v => ((v.1,v.2.2), ((l ++ [m], (match q (m,v.1) with
          | some _ => q
          | none => q.cacheQuery (m,v.1) v.2.1), some (publicKey C d,d.1)),
          if (q (m,v.1)).isSome then true else b))) <$> simTranscript C (publicKey C d) := by
  unfold cmaSim
  conv_lhs =>
    simp only [QueryImpl.Stateful.linkWith_apply_run, cmaFrame, cmaOuterLens, cmaNmaLens,
      PFunctor.Lens.State.mk_get, cmaToNma, cmaSignSim, StateT.run_mk,
      simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      liftComp_eq_liftM, nma, nmaPublic, nmaProgram, id_map, StateT.run_bind,
      pure_bind, bind_map_left, map_bind, Functor.map_map, QueryImpl.Stateful.Frame.linkReshape,
      PFunctor.Lens.State.mk_put, Prod.mk.eta]
  rw [sim_draw, bind_map_left, map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun v => ?_
  cases hc : q.toFn (m,v.1) <;> simp only [hc, Function.comp_apply] <;> exact .rfl

#print axioms sim_sign
end
end ProjectB.RepeatCost
end

-- Wrap
section
/-! Exact laws for the pinned VCVio signed candidate and freshness wrapper.
The caller's private state is separate from the chronological signing log. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
open FiatShamir.Stateful
namespace ProjectB.RepeatCost
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (p : Stmt C)

def wrap (x : Prog M X n (Output M X n)) (l : List M) :
    OracleComp (cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)) Bool :=
  (simulateQ (cmaSignLogImpl (M := M) (Commit := X × X) (Chal := ZMod n)
    (Resp := ZMod n) (Stmt := Stmt C))
    (liftM x : OracleComp (cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)) _)).run l >>=
    fun z => verifyFreshComp (sigma C) (keyGen C) M ((p,z.1),z.2)

lemma wrap_pure (a : Output M X n) (l : List M) :
    wrap C p (pure a) l = verifyFreshComp (sigma C) (keyGen C) M ((p,a),l) := by
  simp [wrap]

lemma wrap_unif (j : ℕ) (f : Fin (j+1) → Prog M X n (Output M X n)) (l : List M) :
    wrap C p (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inl (.inl j))) >>= f) l =
      (liftM ((cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)).query (.unif j)) >>=
        fun v => wrap C p (f v) l) := by
  have step : (liftM (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inl (.inl j))) :
      Prog M X n (Fin (j + 1))) :
      OracleComp (cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)) (Fin (j + 1))) =
      liftM ((cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)).query (.unif j)) := by
    rw [← liftComp_eq_liftM, liftComp_liftM_query]
    rfl
  simp [wrap, liftM_bind, step, cmaSignLogImpl, bind_assoc]

lemma wrap_hash (a : M × X × X) (f : ZMod n → Prog M X n (Output M X n)) (l : List M) :
    wrap C p (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inl (.inr a))) >>= f) l =
      (liftM ((cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)).query (.ro a)) >>=
        fun v => wrap C p (f v) l) := by
  have step : (liftM (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inl (.inr a))) :
      Prog M X n (ZMod n)) :
      OracleComp (cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)) (ZMod n)) =
      liftM ((cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)).query (.ro a)) := by
    rw [← liftComp_eq_liftM, liftComp_liftM_query]
    rfl
  simp [wrap, liftM_bind, step, cmaSignLogImpl, bind_assoc]

lemma wrap_sign (m : M) (f : ((X × X) × ZMod n) → Prog M X n (Output M X n)) (l : List M) :
    wrap C p (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= f) l =
      (liftM ((cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)).query (.sign m)) >>=
        fun v => wrap C p (f v) (l ++ [m])) := by
  have step : (liftM (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) :
      Prog M X n ((X × X) × ZMod n)) :
      OracleComp (cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)) ((X × X) × ZMod n)) =
      liftM ((cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)).query (.sign m)) := by
    rw [← liftComp_eq_liftM, liftComp_liftM_query]
    rfl
  simp [wrap, liftM_bind, step, cmaSignLogImpl, bind_assoc]

lemma wrap_start (B : SignatureAlg.UnforgeableAdversary (scheme C M)) :
    signedFreshAdv (sigma C) (keyGen C) M B =
      (liftM ((cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)).query .pk) >>=
        fun q => wrap C q (B.main q) []) := by
  simp [signedFreshAdv, signedCandidateAdv, candidateAdv, postKeygenCandidateAdv,
    cmaSignLogImpl, wrap, bind_assoc]

#print axioms wrap_pure
#print axioms wrap_unif
#print axioms wrap_hash
#print axioms wrap_sign
#print axioms wrap_start

end
end ProjectB.RepeatCost
end

-- Run
section
/-! Running the actual named VCVio simulator, with its own public and private
state. The final state is projected away exactly as in the pinned runProb. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open FiatShamir.Stateful
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

abbrev CS (M : Type) := cmaSpec M (X × X) (ZMod n) (ZMod n) (Stmt C)
abbrev SS (M : Type) := CmaState M (X × X) (ZMod n) (Stmt C) (ZMod n)
abbrev engine (M : Type) [DecidableEq M] :=
  cmaSim M (X × X) (ZMod n) (keyGen C) (simTranscript C)

def play (s : SS C M) (x : OracleComp (CS C M) Bool) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (engine C M) x).run s

lemma play_query (s : SS C M) (i : (CS C M).Domain)
    (f : (CS C M).Range i → OracleComp (CS C M) Bool) :
    play C s (liftM ((CS C M).query i) >>= f) =
      ((engine C M i).run s >>= fun z => play C z.2 (f z.1)) := by
  simp only [play, simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, map_bind]
  rfl

lemma play_pure (s : SS C M) (b : Bool) : play C s (pure b) = pure b := by
  simp [play]

def experiment (B : SignatureAlg.UnforgeableAdversary (scheme C M)) : ProbComp Bool :=
  play C (cmaInit M (X × X) (ZMod n) (Stmt C) (ZMod n))
    (signedFreshAdv (sigma C) (keyGen C) M B)

abbrev Logs (M : Type) := List (Bool × M)

def onlyTrue (l : Logs M) : Prop := ∀ m : M, (false,m) ∉ l

omit [DecidableEq M] in
lemma extend (l : Logs M) (hl : onlyTrue l) (m : M) : onlyTrue (l ++ [(true,m)]) := by
  intro u
  simp [hl u]

def endQuery (d : EvenNonce C) (z : Output M X n) (l : Logs M) :=
  verifyFreshComp (sigma C) (keyGen C) (Bool × M) ((publicKey C d,((false,z.1),z.2)),l)

lemma end_eq (d : EvenNonce C) (z : Output M X n) (l : Logs M) (hl : onlyTrue l) :
    endQuery C d z l =
      (liftM ((CS C (Bool × M)).query (.ro ((false,z.1),z.2.1))) >>=
        fun e => pure ((model C d id).accept z.2.1 e z.2.2)) := by
  simp only [endQuery, verifyFreshComp, hl z.1, decide_false, Bool.not_false, Bool.true_and,
    SourceSigAlg, FiatShamir.inROM, FiatShamir, liftM_bind, liftM_pure, bind_assoc, pure_bind]
  rfl

omit [Fact n.Prime] in
lemma sign_cache (t : View M X n) (a : M × X × X) (e r : ZMod n) :
    (match (tagged t) (label true a) with
      | some _ => tagged t
      | none => (tagged t).cacheQuery (label true a) e) =
      tagged (recordSign t a ((t.S a).getD e) r) := by
  rw [tagged_sign, ← signer_lookup]
  cases h : tagged t (label true a) with
  | none => rfl
  | some v =>
    apply QueryCache.ext
    intro b
    by_cases he : b = label true a
    · subst b
      rw [QueryCache.cacheQuery_self, h]
      rfl
    · exact (QueryCache.cacheQuery_of_ne _ _ he).symm

#print axioms play_query
#print axioms end_eq
#print axioms sign_cache
end
end ProjectB.RepeatCost
end

-- Memo
section
/-! A response-storing variant of the two-label adapter.
Forward every signing query, but if the same message and commitment
have already occurred, return the first response at that address.
Only the signing replies observed by this adapter are needed. -/
open OracleSpec OracleComp

namespace ProjectB.RepeatCost

variable {M C D R PK SK : Type} [DecidableEq M] [DecidableEq C]

abbrev TableR (M C R : Type) := M × C → Option R

def memoRoute : QueryImpl (Spec M C D R)
    (StateT (TableR M C R) (OracleComp (Spec (Bool × M) C D R)))
  | .inl (.inl n) => fun w =>
      (fun z => (z,w)) <$> (liftM ((Spec (Bool × M) C D R).query (.inl (.inl n))) :
         OracleComp (Spec (Bool × M) C D R) _)
  | .inl (.inr a) => fun w =>
      (fun z => (z,w)) <$> (liftM ((Spec (Bool × M) C D R).query
        (.inl (.inr (((w a).isSome,a.1),a.2)))) :
          OracleComp (Spec (Bool × M) C D R) _)
  | .inr m => fun w =>
      (fun v : C × R =>
        let r := (w (m,v.1)).getD v.2
        ((v.1,r),Function.update w (m,v.1) (some r))) <$>
        (liftM ((Spec (Bool × M) C D R).query (.inr (true,m))) :
          OracleComp (Spec (Bool × M) C D R) _)

def memoRouted (x : OracleComp (Spec M C D R) (M × C × R)) (w : TableR M C R) :
    OracleComp (Spec (Bool × M) C D R) ((Bool × M) × C × R) :=
  (fun z => ((false, z.1.1), z.1.2)) <$> (simulateQ memoRoute x).run w

section equations
variable (w : TableR M C R)

lemma memo_pure (a : M × C × R) :
    memoRouted (D := D) (pure a) w = pure ((false,a.1),a.2) := by
  simp [memoRouted]

lemma memo_unif (n : ℕ) (f : Fin (n+1) → OracleComp (Spec M C D R) (M × C × R)) :
    memoRouted (liftM ((Spec M C D R).query (.inl (.inl n))) >>= f) w =
      (liftM ((Spec (Bool × M) C D R).query (.inl (.inl n))) >>=
        fun v => memoRouted (f v) w) := by
  have hh : (memoRoute (M := M) (C := C) (R := R) (D := D) (.inl (.inl n))).run w =
      (fun z => (z,w)) <$> (liftM ((Spec (Bool × M) C D R).query (.inl (.inl n))) :
         OracleComp (Spec (Bool × M) C D R) _) := rfl
  simp only [memoRouted, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, id_eq, StateT.run_bind, hh, bind_map_left, map_bind]

lemma memo_hash (a : M × C) (f : D → OracleComp (Spec M C D R) (M × C × R)) :
    memoRouted (liftM ((Spec M C D R).query (.inl (.inr a))) >>= f) w =
      (liftM ((Spec (Bool × M) C D R).query (.inl (.inr
        (((w a).isSome,a.1),a.2)))) >>= fun v => memoRouted (f v) w) := by
  have hh : (memoRoute (D := D) (.inl (.inr a))).run w =
      (fun z => (z,w)) <$> (liftM ((Spec (Bool × M) C D R).query
        (.inl (.inr (((w a).isSome,a.1),a.2)))) :
          OracleComp (Spec (Bool × M) C D R) D) := rfl
  simp only [memoRouted, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, id_eq, StateT.run_bind, hh, bind_map_left, map_bind]
  rfl

lemma memo_sign (m : M) (f : C × R → OracleComp (Spec M C D R) (M × C × R)) :
    memoRouted (liftM ((Spec M C D R).query (.inr m)) >>= f) w =
      (liftM ((Spec (Bool × M) C D R).query (.inr (true,m))) >>=
        fun v =>
          let r := (w (m,v.1)).getD v.2
          memoRouted (f (v.1,r)) (Function.update w (m,v.1) (some r))) := by
  have hh : (memoRoute (D := D) (.inr m)).run w =
      (fun v : C × R =>
        let r := (w (m,v.1)).getD v.2
        ((v.1,r),Function.update w (m,v.1) (some r))) <$>
        (liftM ((Spec (Bool × M) C D R).query (.inr (true,m))) :
          OracleComp (Spec (Bool × M) C D R) _) := rfl
  simp only [memoRouted, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, id_eq, StateT.run_bind, hh, bind_map_left, map_bind]
  rfl

end equations

def memoAdapt {src : Game M C D R PK SK} (dst : Game (Bool × M) C D R PK SK)
    (A : SignatureAlg.StrongUnforgeableAdversary src) :
    SignatureAlg.UnforgeableAdversary dst where
  main pk := memoRouted (A.main pk) (fun _ => none)

theorem memo_budget {src : Game M C D R PK SK} (dst : Game (Bool × M) C D R PK SK)
    (A : SignatureAlg.StrongUnforgeableAdversary src) (s h : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h) :
    ∀ pk, FiatShamir.signHashQueryBound (Bool × M) ((memoAdapt dst A).main pk) s h := by
  intro pk
  unfold FiatShamir.signHashQueryBound memoAdapt memoRouted
  simp only [isQueryBoundP_map_iff]
  constructor
  · refine IsQueryBoundP.simulateQ_run_of_step (hQ pk).1 ?_ ?_ (fun _ => none)
    all_goals
      rintro ((n | mc) | m) h' w <;>
        simp [memoRoute, StateT.run, isQueryBoundP_query_iff] at h' ⊢
  · refine IsQueryBoundP.simulateQ_run_of_step (hQ pk).2 ?_ ?_ (fun _ => none)
    all_goals
      rintro ((n | mc) | m) h' w <;>
        simp [memoRoute, StateT.run, isQueryBoundP_query_iff] at h' ⊢

#print axioms memo_pure
#print axioms memo_unif
#print axioms memo_hash
#print axioms memo_sign
#print axioms memo_budget
end ProjectB.RepeatCost
end

-- Mirrors
section
/-! Consistency of the adapter's public response history with the labelled
signing challenges. The adapter only stores replies, never challenges. -/
open Taproot Taproot.BIP340Security TwoLabels

namespace ProjectB.RepeatCost
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) (d : EvenNonce C)

def Mirrors (t : View M X n) (w : TableR M (X × X) (ZMod n)) : Prop :=
  (∀ a, (w a).isSome = (t.S a).isSome) ∧
  (∀ m k e, t.S (m,(model C d id).com k) = some e →
    w (m,(model C d id).com k) = some ((model C d id).reply k e))

theorem mirrors_empty :
    Mirrors C d (empty : View M X n) (fun _ => none) := by
  simp [Mirrors, empty]

variable [DecidableEq M] {t : View M X n} {w : TableR M (X × X) (ZMod n)}

theorem mirrors_hash (hw : Mirrors C d t w) (a : M × X × X) (e : ZMod n) :
    Mirrors C d (recordHash t a e) w := by
  unfold recordHash
  split <;> exact hw

theorem mirrors_sign (hw : Mirrors C d t w) (m : M) (k : EvenNonce C) (e : ZMod n) :
    Mirrors C d (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))
      (Function.update w (m,(model C d id).com k) (some ((model C d id).reply k e))) := by
  constructor
  · intro a
    by_cases ha : a = (m,(model C d id).com k)
    · subst a
      simp [recordSign]
    · simp only [recordSign, Function.update_of_ne ha, hw.1 a]
  · intro m' k' e' hs
    by_cases ha : (m',(model C d id).com k') = (m,(model C d id).com k)
    · have hm : m' = m := congrArg Prod.fst ha
      have hk : k' = k := (model C d id).inj (congrArg Prod.snd ha)
      subst m'
      subst k'
      simp only [recordSign, Function.update_self, Option.some.injEq] at hs
      subst e'
      rw [Function.update_self]
    · simp only [recordSign, Function.update_of_ne ha] at hs
      rw [Function.update_of_ne ha]
      exact hw.2 m' k' e' hs

theorem memo_seen {seen : List (M × X × X)} (hw : Mirrors C d t w)
    (ht : CacheReview.Tracks t seen) (a : M × X × X) :
    (w a).isSome = decide (a ∈ seen) := by
  rw [hw.1 a]
  by_cases ha : a ∈ seen
  · rw [(ht a).mp ha, decide_eq_true ha]
  · rw [decide_eq_false ha]
    exact Bool.eq_false_iff.mpr (fun h => ha ((ht a).mpr h))

#print axioms mirrors_empty
#print axioms mirrors_hash
#print axioms mirrors_sign
#print axioms memo_seen

end
end ProjectB.RepeatCost
end

-- Evaluation
section
/-! Exact public transitions of the actual simulator, with both logs updated
in lockstep and the programming flag left arbitrary. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open FiatShamir.Stateful
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

def score (x : Prog (Bool × M) X n (Output (Bool × M) X n))
    (t : View M X n) (l : Logs M) (b : Bool) : ℝ :=
  win (play C ((l, tagged t, some (publicKey C d, d.1)),b) (wrap C (publicKey C d) x l))

theorem score_initial (B : SignatureAlg.UnforgeableAdversary (scheme C (Bool × M))) :
    win (experiment C B) =
      mean (fun k : EvenNonce C => score C k (B.main (publicKey C k)) empty [] false) := by
  unfold experiment
  rw [wrap_start, play_query]
  refine (win_congr ((sim_pk C (Bool × M)).bind_left _)).trans ?_
  simp only [bind_assoc, pure_bind]
  rw [win_uniform, mean]
  simp only [score, (CacheReview.init (M := M) (C := X × X) (D := ZMod n) (R := ZMod n)).2.2]

variable (t : View M X n) (l : Logs M) (b : Bool)

theorem score_terminal (z : Output M X n) (hl : onlyTrue l) (seen : Addresses M X) :
    score C d (pure ((false,z.1),z.2)) t l b = win (rightGame C d (pure z) t seen) := by
  unfold score
  rw [wrap_pure]
  change win (play C _ (endQuery C d z l)) = _
  rw [end_eq C d z l hl, play_query, sim_ro, bind_map_left]
  simp only [play_pure, bind_pure_comp, rightGame, routed_pure, withLog_pure,
    targetEnd, exec_map, fresh_rev, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d]
  simp [Functor.map_map]

theorem score_unif (j : ℕ)
    (f : Fin (j+1) → Prog (Bool × M) X n (Output (Bool × M) X n)) :
    score C d (liftM ((Spec (Bool × M) (X × X) (ZMod n) (ZMod n)).query
      (.inl (.inl j))) >>= f) t l b = mean (fun v => score C d (f v) t l b) := by
  unfold score
  rw [wrap_unif, play_query, sim_unif, bind_map_left, win_query]
  rfl

theorem score_hash (seen : Addresses M X) (ht : Tracks t seen) (a : M × X × X)
    (f : ZMod n → Prog (Bool × M) X n (Output (Bool × M) X n)) :
    score C d (liftM ((Spec (Bool × M) (X × X) (ZMod n) (ZMod n)).query
      (.inl (.inr (label (decide (a ∈ seen)) a)))) >>= f) t l b =
      pick (visible t a) (fun e => score C d (f e) (recordHash t a e) l b) := by
  unfold score
  rw [wrap_hash, play_query, sim_ro, bind_map_left]
  have hro : ro (label (decide (a ∈ seen)) a) (tagged t) =
      (fun e => (e,tagged (recordHash t a e))) <$> answer (visible t a) := by
    convert hash_labelled ht a using 1
    all_goals congr 3
  rw [hro, bind_map_left, win_answer]

#print axioms score_initial
#print axioms score_terminal
#print axioms score_hash
#print axioms score_unif
end
end ProjectB.RepeatCost

/-! The reply follows the new draw. The programmed table follows the first
draw. These are deliberately different on a collision. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open FiatShamir.Stateful
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

theorem score_sign (t : View M X n) (l : Logs M) (b : Bool) (m : M)
    (f : ((X × X) × ZMod n) → Prog (Bool × M) X n (Output (Bool × M) X n)) :
    score C d (liftM ((Spec (Bool × M) (X × X) (ZMod n) (ZMod n)).query
      (.inr (true,m))) >>= f) t l b =
    mean (fun k : EvenNonce C => mean (fun e : ZMod n =>
      let a := (m,(model C d id).com k)
      let old := (t.S a).getD e
      score C d (f (a.2,(model C d id).reply k e))
        (recordSign t a old ((model C d id).reply k old))
        (l ++ [(true,m)]) (if (t.S a).isSome then true else b))) := by
  unfold score
  rw [wrap_sign, play_query]
  refine (win_congr ((sim_sign C d (true,m) l (tagged t) b).bind_left _)).trans ?_
  rw [bind_map_left]
  refine (win_congr ((sim_law C d).bind_left _)).trans ?_
  simp only [bind_assoc, pure_bind]
  rw [win_uniform, mean]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [win_uniform, mean]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro e _
  have cs := sign_cache t (m,(model C d id).com k) e
    ((model C d id).reply k ((t.S (m,(model C d id).com k)).getD e))
  simp only [label] at cs
  erw [← cs]
  cases hv : (tagged t).toFn ((true,m), (model C d id).com k) <;>
    simp only [show t.S (m, (model C d id).com k) = _ from hv]

#print axioms score_sign
end
end ProjectB.RepeatCost
end

-- Dominance
section
/-! No change to Project A's clean score or to the original adapter.
The comparison itself is independent of budgets. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open FiatShamir.Stateful
open scoped ENNReal
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

theorem clean_dominated (x : Prog M X n (Output M X n)) (t : View M X n)
    (seen : Addresses M X) (ht : Tracks t seen) (l : Logs M) (hl : onlyTrue l) (b : Bool) :
    clean C d x t seen ≤ score C d (routed x seen) t l b := by
  induction x using OracleComp.inductionOn generalizing t seen l b with
  | pure z =>
    rw [routed_pure, score_terminal C d t l b z hl seen]
    exact le_rfl
  | query_bind i f ih =>
    rcases i with ((j|a)|m)
    · rw [routed_unif, score_unif]
      exact mean_mono (I := Fin (j+1)) (f := fun v => clean C d (f v) t seen)
        (fun v => ih v _ _ ht _ hl b)
    · rw [routed_hash]
      have h := score_hash C d t l b seen ht a (fun v => routed (f v) seen)
      have step := pick_le_add (visible t a)
        (fun e => clean C d (f e) (recordHash t a e) seen)
        (fun e => score C d (routed (f e) seen) (recordHash t a e) l b) 0
        (fun e => (ih e _ _ (ht.hash a e) _ hl b).trans_eq (add_zero _).symm)
      rw [add_zero, ← h] at step
      convert step using 1
      all_goals congr 8
    · rw [routed_sign, score_sign]
      let P := model C d id
      let F := fun k : EvenNonce C =>
        let a := (m,P.com k)
        if (t.S a).isSome then (0 : ℝ)
        else mean (fun e : ZMod n => clean C d (f (a.2,P.reply k e))
          (recordSign t a e (P.reply k e)) (a::seen))
      refine mean_mono (f := F) ?_
      intro k
      dsimp only [F,P]
      cases he : t.S (m,(model C d id).com k) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none]
        refine mean_mono ?_
        intro e
        exact ih _ _ _ (ht.sign _ _ _) _ (extend l hl m) b
      | some v =>
        simp only [Option.isSome_some, ite_true]
        rw [← mean_const (I := ZMod n) 0]
        exact mean_mono (fun _ => win_nonneg _)

/-- The comparison actually holds with no structural bounds. -/
theorem clean_sim (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) :
    mean (fun k : EvenNonce C => clean C k (A.main (publicKey C k)) empty []) ≤
      win (simGame C A) := by
  change _ ≤ win (experiment C (adapt (scheme C (Bool × M)) A))
  rw [score_initial]
  exact mean_mono (fun k => clean_dominated C k (A.main (publicKey C k)) empty []
    CacheReview.init.1 [] (by simp [onlyTrue]) false)

theorem sim_goal (T : Type) [DecidableEq T] : SimGoal C T :=
  fun A _ _ _ _ => clean_sim C A

theorem repeat_reduction
    (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := adapt (scheme C (Bool × M)) A
    let a := SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A -
      ENNReal.ofReal (refinedLoss C s h)
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod n)) ≤
      Pr{let x ← (dlogExperiment C (dlogOfKeyRecovery C
        (FiatShamir.cmaReduction (sigma C) (keyGen C) (Bool × M)
          (simTranscript C) B h)))}[x = true] :=
  conditional C (sim_goal C M) A s h hq hh

#check sim_goal
#check clean_sim
#check repeat_reduction
#print axioms clean_dominated
#print axioms clean_sim
#print axioms sim_goal
#print axioms repeat_reduction
end
end ProjectB.RepeatCost
end

-- Exact
section
/-! Exact success probability under the linked simulator with response reuse.
The original labelled experiment on the left still uses the original adapter.
The right runs an ordinary adversary that has access only to its own history. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open FiatShamir.Stateful
open scoped ENNReal
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

private lemma avg_eq {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i = g i) :
    mean f = mean g := congrArg mean (funext h)

theorem exact_at (x : Prog M X n (Output M X n)) (t : View M X n)
    (seen : Addresses M X) (ht : Tracks t seen)
    (w : TableR M (X × X) (ZMod n)) (hw : Mirrors C d t w)
    (l : Logs M) (hl : onlyTrue l) (b : Bool) :
    win (rightGame C d x t seen) = score C d (memoRouted x w) t l b := by
  induction x using OracleComp.inductionOn generalizing t seen w l b with
  | pure z =>
    rw [memo_pure, score_terminal C d t l b z hl seen]
  | query_bind i f ih =>
    rcases i with ((j|a)|m)
    · rw [right_unif, memo_unif, score_unif]
      exact avg_eq (fun v => ih v _ _ ht _ hw _ hl b)
    · rw [right_hash C d a f t seen ht, memo_hash, memo_seen C d hw ht a]
      erw [score_hash C d t l b seen ht a]
      exact congrArg (pick (visible t a)) (funext fun e =>
        ih e _ _ (ht.hash a e) _ (mirrors_hash C d hw a e) _ hl b)
    · rw [right_sign, memo_sign, score_sign]
      refine avg_eq ?_
      intro k
      let a := (m,(model C d id).com k)
      have next (e : ZMod n) (flag : Bool) :=
        ih ((model C d id).com k,(model C d id).reply k e) _ _
          (ht.sign a e ((model C d id).reply k e)) _ (mirrors_sign C d hw m k e)
          _ (extend l hl m) flag
      dsimp only [a] at next
      dsimp only
      cases he : t.S (m,(model C d id).com k) with
      | none =>
        have hw0 : w (m,(model C d id).com k) = none := by
          have h := hw.1 (m,(model C d id).com k)
          rw [he] at h
          simpa using h
        simp only [hw0, pick, Option.getD_none, Option.isSome_none,
          Bool.false_eq_true, ite_false]
        exact avg_eq (fun e => next e b)
      | some old =>
        have hw1 := hw.2 m k old he
        simp only [hw1, pick, Option.getD_some, Option.isSome_some, ite_true, mean_const]
        exact next old true

/-- Equality of win probabilities, before invoking any forking theorem.
No budget hypotheses and no conditioning on success or on the bad flag. -/
theorem exact_sim (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) :
    win (experiment C (memoAdapt (scheme C (Bool × M)) A)) =
    mean (fun k : EvenNonce C => win (rightGame C k (A.main (publicKey C k)) empty [])) := by
  rw [score_initial]
  symm
  exact avg_eq (fun k => exact_at C k (A.main (publicKey C k)) empty [] CacheReview.init.1
    _ (mirrors_empty C k) [] (by simp [onlyTrue]) false)

theorem exact_advantage (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) :
    SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) (Bool × M))
        (adapt (scheme C (Bool × M)) A) =
      Pr{let b ← experiment C (memoAdapt (scheme C (Bool × M)) A)}[b = true] := by
  rw [right_keys]
  apply (ENNReal.toReal_eq_toReal_iff' (prEvent_ne_top _) (prEvent_ne_top _)).mp
  change win _ = win _
  rw [exact_sim, win_uniform]
  rfl

#check exact_advantage
#print axioms exact_at
#print axioms exact_sim
#print axioms exact_advantage
end
end ProjectB.RepeatCost
end

-- Improved
section
/-! No simulator-loss subtraction remains. The ordinary adversary passed
to the existing fork reduction remembers previously observed responses. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open FiatShamir.Stateful
open scoped ENNReal
namespace ProjectB.RepeatCost
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

theorem memo_transfer (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := memoAdapt (scheme C (Bool × M)) A
    (∀ pk, FiatShamir.signHashQueryBound (Bool × M) (B.main pk) s h) ∧
    SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A ≤
    Pr{let b ← experiment C B}[b = true] + penalty C s h := by
  refine ⟨memo_budget _ A s h hq, ?_⟩
  have ht := transfer C M A s h hq hh
  rw [exact_advantage C A] at ht
  exact ht

theorem memo_reduction (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    let B := memoAdapt (scheme C (Bool × M)) A
    let a := SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A - penalty C s h
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod n)) ≤
      Pr{let x ← (dlogExperiment C (dlogOfKeyRecovery C
        (FiatShamir.cmaReduction (sigma C) (keyGen C) (Bool × M)
          (simTranscript C) B h)))}[x = true] := by
  let B := memoAdapt (scheme C (Bool × M)) A
  obtain ⟨hb,cmp⟩ := memo_transfer C A s h hq hh
  have hf := cmaSim_signedFreshAdv_le_fork (sigma C) (keyGen C) (Bool × M) B
    (simTranscript C) s h hb
  have he := FiatShamir.euf_nma_bound (sigma C) (keyGen C) (Bool × M)
    (sigma_speciallySound C)
    (FiatShamir.cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B) h
  rw [hardRelationExperiment_eq_dlog] at he
  have lower := (tsub_le_iff_right.mpr cmp).trans hf
  refine le_trans ?_ he
  gcongr

omit [DecidableEq X] in
theorem strict_saving (s h : ℕ) (hs : 2 ≤ s) :
    (↑(cost (Fintype.card (EvenNonce C)) n s h) : ℝ) < refinedLoss C s h := by
  unfold refinedLoss
  have h1 : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  exact lt_add_of_pos_right _ (div_pos (div_pos (mul_pos (by positivity)
    (sub_pos.mpr h1)) (by norm_num)) (by positivity))

omit [DecidableEq X] in
theorem zero_public_hash (s : ℕ) : penalty C s 0 = 0 := by
  have hz : cost (Fintype.card (EvenNonce C)) n s 0 = 0 := by
    induction s with
    | zero => rfl
    | succ s ih => simp [cost, ih]
  simp [penalty, hz]

section
open Taproot.Secp256k1

theorem secp_memo_reduction (A : SignatureAlg.StrongUnforgeableAdversary (scheme secp256k1 M))
    (s h : ℕ) (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce secp256k1)) :
    let B := memoAdapt (scheme secp256k1 (Bool × M)) A
    let a := SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := F × F) (Chal := ZMod Secp256k1.n) M) A -
      penalty secp256k1 s h
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod Secp256k1.n)) ≤
      Pr{let x ← (dlogExperiment secp256k1 (dlogOfKeyRecovery secp256k1
        (FiatShamir.cmaReduction (sigma secp256k1) (keyGen secp256k1) (Bool × M)
          (simTranscript secp256k1) B h)))}[x = true] :=
  memo_reduction secp256k1 A s h hq hh
end

#check memo_transfer
#check memo_reduction
#check secp_memo_reduction
#print axioms memo_transfer
#print axioms memo_reduction
#print axioms strict_saving
#print axioms zero_public_hash
#print axioms secp_memo_reduction
end
end ProjectB.RepeatCost
end
