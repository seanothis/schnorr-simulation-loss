import TwoLabels
import Adapter
import VCVio.CryptoFoundations.FiatShamir.Sigma

/-! Private local lemmas for the Project B transfer problem.
No assumption of equality between the source and labelled experiments.
Each cache represents the finite state of its own execution. -/
namespace ProjectB.CacheReview
open OracleSpec OracleComp TwoLabels
set_option autoImplicit false
variable {M C D R : Type}

/-- Source and labelled representations of a finite state. -/
def source (t : State M C D R) : (M × C →ₒ D).QueryCache :=
  ⟨fun a => visible t a⟩
def tagged (t : State M C D R) : ((Bool × M) × C →ₒ D).QueryCache :=
  ⟨fun a => if a.1.1 then t.S (a.1.2,a.2) else t.H (a.1.2,a.2)⟩
def label (b : Bool) (a : M × C) := ((b,a.1),a.2)

/-- Equality of lists is unnecessary. Track membership in both directions. -/
def Tracks (t : State M C D R) (seen : List (M × C)) : Prop :=
  ∀ a, a ∈ seen ↔ (t.S a).isSome = true

theorem init : Tracks (empty : State M C D R) [] ∧
    source (empty : State M C D R) = ∅ ∧ tagged (empty : State M C D R) = ∅ := by
  refine ⟨by simp [Tracks, empty], rfl, ?_⟩
  apply QueryCache.ext
  rintro ⟨⟨b, m⟩, c⟩
  cases b <;> rfl

variable [DecidableEq M] [DecidableEq C]
variable {t : State M C D R} {seen : List (M × C)}

theorem Tracks.hash (h : Tracks t seen) (a : M × C) (e : D) :
    Tracks (recordHash t a e) seen := by
  unfold recordHash
  split <;> exact h

theorem Tracks.sign (h : Tracks t seen) (a : M × C) (e : D) (r : R) :
    Tracks (recordSign t a e r) (a :: seen) := by
  intro b
  by_cases same : b = a
  · subst b; simp [recordSign]
  · simp [recordSign, same, h b]

theorem lookup (h : Tracks t seen) (a : M × C) :
    tagged t (label (decide (a ∈ seen)) a) = visible t a := by
  by_cases ha : a ∈ seen
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((h a).mp ha)
    simp [label, tagged, visible, ha, he]
  · have hs : t.S a = none := by
      cases he : t.S a with
      | none => rfl
      | some v => exact (ha ((h a).mpr (by simp [he]))).elim
    simp [label, tagged, visible, ha, hs]

omit [DecidableEq M] [DecidableEq C] in
theorem final_lookup (t : State M C D R) (a : M × C) :
    tagged t (label false a) = t.H a := rfl
omit [DecidableEq M] [DecidableEq C] in
theorem signer_lookup (t : State M C D R) (a : M × C) :
    tagged t (label true a) = t.S a := rfl

/-- Cache updates after the signer uses a given challenge. -/
theorem tagged_sign (a : M × C) (e : D) (r : R) :
    tagged (recordSign t a e r) = (tagged t).cacheQuery (label true a) e := by
  apply QueryCache.ext
  rintro ⟨⟨b,m⟩,c⟩
  rcases a with ⟨m',c'⟩
  cases b <;> by_cases hm : m = m' <;> by_cases hc : c = c' <;>
    subst_vars <;> simp_all [label, tagged, recordSign, QueryCache.cacheQuery, Function.update_apply]

theorem source_sign (a : M × C) (e : D) (r : R) :
    source (recordSign t a e r) = (source t).cacheQuery a e := by
  apply QueryCache.ext
  intro b
  by_cases hb : b = a
  · subst b; rw [QueryCache.cacheQuery_self]; simp [source, visible, recordSign]
  · rw [QueryCache.cacheQuery_of_ne _ _ hb]; simp [source, visible, recordSign, hb]

omit [DecidableEq M] [DecidableEq C] in
theorem unsigned {a : M × C} (ha : visible t a = none) :
    t.S a = none ∧ t.H a = none := by
  cases hs : t.S a <;> simp [visible, hs] at ha ⊢
  exact ha

theorem tagged_hash_miss (h : Tracks t seen) (a : M × C) (miss : visible t a = none) (e : D) :
    tagged (recordHash t a e) =
      (tagged t).cacheQuery (label (decide (a ∈ seen)) a) e := by
  have hs := (unsigned (a := a) miss).1
  have nseen : a ∉ seen := by simp [h a, hs]
  have ea : decide (a ∈ seen) = false := by simp [nseen]
  rw [ea]
  simp only [recordHash, hs, Option.isSome_none, Bool.false_eq_true, ite_false]
  apply QueryCache.ext
  rintro ⟨⟨b,m⟩,c⟩
  rcases a with ⟨m',c'⟩
  cases b <;> by_cases hm : m = m' <;> by_cases hc : c = c' <;>
    subst_vars <;> simp_all [label, tagged, QueryCache.cacheQuery, Function.update_apply]

theorem source_hash_miss (a : M × C) (miss : visible t a = none) (e : D) :
    source (recordHash t a e) = (source t).cacheQuery a e := by
  have hs := (unsigned (a := a) miss).1
  apply QueryCache.ext
  intro b
  by_cases hb : b = a
  · subst b; rw [QueryCache.cacheQuery_self]; simp [source, visible, recordHash, hs]
  · rw [QueryCache.cacheQuery_of_ne _ _ hb]; simp [source, visible, recordHash, hb, hs]

theorem hash_hit (a : M × C) (e : D) (hit : visible t a = some e) :
    recordHash t a e = t := by
  cases hs : t.S a with
  | some _ => simp [recordHash, hs]
  | none =>
    simp [visible, hs] at hit
    simp [recordHash, hs, ← hit]

/-- Re-associate the finite log, without requiring the same insertion order. -/
def logView (l : Returned M C R) : (M →ₒ C × R).QueryLog :=
  l.map (fun p => ⟨p.1.1, p.1.2, p.2⟩)

theorem log_exact [DecidableEq R] (l : Returned M C R) (a : M × C) (r : R) :
    SignatureAlg.signingLogContains (logView l) a.1 (a.2,r) = true ↔ (a,r) ∈ l := by
  rcases a with ⟨m,c⟩
  induction l with
  | nil => simp [logView]
  | cons p l ih =>
    rcases p with ⟨⟨m',c'⟩,r'⟩
    simp [logView, SignatureAlg.signingLogContains, and_assoc] at ih ⊢

def taggedLog (l : Returned M C R) : ((Bool × M) →ₒ C × R).QueryLog :=
  l.map (fun p => ⟨(true,p.1.1), p.1.2, p.2⟩)

omit [DecidableEq C] in
theorem fresh (l : Returned M C R) (m : M) :
    (taggedLog l).wasQueried (false,m) = false := by
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst]
  simp [taggedLog, List.mem_map]

/-- The actual adapter asks at exactly this labelled address. -/
theorem route_hash (a : M × C) (seen : List (M × C)) :
    (ProjectB.route (D := D) (R := R) (.inl (.inr a))).run seen =
      (fun z => (z,seen)) <$> (liftM ((ProjectB.Spec (Bool × M) C D R).query
        (.inl (.inr (label (decide (a ∈ seen)) a)))) :
         OracleComp (ProjectB.Spec (Bool × M) C D R) D) := rfl

theorem route_sign (m : M) (seen : List (M × C)) :
    (ProjectB.route (D := D) (R := R) (.inr m)).run seen =
      (fun z : C × R => (z,(m,z.1) :: seen)) <$> (liftM ((ProjectB.Spec (Bool × M) C D R).query
        (.inr (true,m))) : OracleComp (ProjectB.Spec (Bool × M) C D R) (C × R)) := rfl

variable [SampleableType D]

def answer : Option D → ProbComp D
  | none => $ᵗ D
  | some e => pure e

private theorem cached {I : Type} [DecidableEq I]
    (cache : (I →ₒ D).QueryCache) (a : I) (v : Option D)
    (upd : D → (I →ₒ D).QueryCache) (val : cache a = v)
    (miss : ∀ e, v = none → upd e = cache.cacheQuery a e)
    (hit : ∀ e, v = some e → upd e = cache) :
    ((randomOracle : QueryImpl (I →ₒ D) (StateT (I →ₒ D).QueryCache ProbComp)) a).run cache =
      (fun e => (e,upd e)) <$> answer v := by
  cases v with
  | none =>
    rw [randomOracle, QueryImpl.withCaching_run_none _ val]
    simp only [fun e => miss e rfl, answer, uniformSampleImpl]
  | some e =>
    rw [randomOracle, QueryImpl.withCaching_run_some _ val]
    simp [answer, hit e rfl]

omit [SampleableType D] in
private theorem same_cache {I : Type} [DecidableEq I]
    (cache : (I →ₒ D).QueryCache) (a : I) (e : D) (he : cache a = some e) :
    cache.cacheQuery a e = cache := by
  apply QueryCache.ext
  intro b
  by_cases hb : b = a
  · subst b; rw [QueryCache.cacheQuery_self, he]
  · exact QueryCache.cacheQuery_of_ne _ _ hb

abbrev ro {I : Type} [DecidableEq I] (a : I) (cache : (I →ₒ D).QueryCache) :=
  ((randomOracle : QueryImpl (I →ₒ D) (StateT (I →ₒ D).QueryCache ProbComp)) a).run cache

theorem hash_labelled (h : Tracks t seen) (a : M × C) :
    ro (label (decide (a ∈ seen)) a) (tagged t) =
      (fun e => (e,tagged (recordHash t a e))) <$> answer (visible t a) :=
  cached (tagged t) _ (visible t a) (fun e => tagged (recordHash t a e)) (lookup h a)
    (fun e hv => tagged_hash_miss h a hv e)
    (fun e hv => congrArg tagged (hash_hit a e hv))

theorem hash_source (t : State M C D R) (a : M × C) :
    ro a (source t) =
      (fun e => (e,source (recordHash t a e))) <$> answer (visible t a) :=
  cached (source t) a (visible t a) (fun e => source (recordHash t a e)) rfl
    (fun e hv => source_hash_miss a hv e)
    (fun e hv => congrArg source (hash_hit a e hv))

theorem sign_labelled (t : State M C D R) (a : M × C) (reply : D → R) :
    ro (label true a) (tagged t) =
      (fun e => (e,tagged (recordSign t a e (reply e)))) <$> answer (t.S a) := by
  refine cached (tagged t) _ (t.S a) (fun e => tagged (recordSign t a e (reply e)))
    rfl (fun e _ => tagged_sign a e _) ?_
  intro e he
  rw [tagged_sign]
  exact same_cache _ _ _ he

theorem sign_source (t : State M C D R) (a : M × C) (reply : D → R) :
    ro a (source t) =
      (fun e => (e,source (recordSign t a e (reply e)))) <$> answer (visible t a) := by
  refine cached (source t) _ (visible t a) (fun e => source (recordSign t a e (reply e)))
    rfl (fun e _ => source_sign a e _) ?_
  intro e he
  rw [source_sign]
  exact same_cache _ _ _ he

theorem final_value {I : Type} [DecidableEq I] (cache : (I →ₒ D).QueryCache) (a : I) :
    Prod.fst <$> ro a cache = answer (cache a) := by
  unfold ro
  rw [cached cache a (cache a) (fun e => cache.cacheQuery a e) rfl
    (fun _ _ => rfl) (fun e he => same_cache cache a e he)]
  simp [Functor.map_map]

theorem verify_labelled (t : State M C D R) (a : M × C) :
    Prod.fst <$> ro (label false a) (tagged t) = answer (t.H a) :=
  final_value (tagged t) (label false a)

theorem verify_source (t : State M C D R) (a : M × C) :
    Prod.fst <$> ro a (source t) = answer (visible t a) :=
  final_value (source t) a

/-- The stateful operator is the one used by the typed ROM simulator. -/
theorem simulate_lookup {I : Type} [DecidableEq I] (cache : (I →ₒ D).QueryCache) (a : I) :
    (simulateQ (I →ₒ D).romImpl (HasQuery.query a)).run cache = ro a cache := by
  have hh : simulateQ (I →ₒ D).romImpl (HasQuery.query a) =
      (randomOracle : QueryImpl (I →ₒ D) (StateT (I →ₒ D).QueryCache ProbComp)) a :=
    roSim.simulateQ_HasQuery_query randomOracle a
  exact congrArg (fun x => StateT.run x cache) hh

omit [SampleableType D] in
/-- At the same address, hash-after-sign reads S, while final verification
under label false still reads H. No equation equates their contents. -/
theorem distinct_reads (a : M × C) (old new : D) (r : R) (ne : old ≠ new) :
    let first := recordHash (empty : State M C D R) a old
    let later := recordSign first a new r
    visible later a = some new ∧ later.H a = some old ∧
      tagged later (label (decide (a ∈ [a])) a) ≠ tagged later (label false a) := by
  simp [visible, tagged, label, recordSign, recordHash, empty, Ne.symm ne]

end ProjectB.CacheReview

#print axioms ProjectB.CacheReview.init
#print axioms ProjectB.CacheReview.Tracks.hash
#print axioms ProjectB.CacheReview.Tracks.sign
#print axioms ProjectB.CacheReview.lookup
#print axioms ProjectB.CacheReview.final_lookup
#print axioms ProjectB.CacheReview.signer_lookup
#print axioms ProjectB.CacheReview.tagged_sign
#print axioms ProjectB.CacheReview.source_sign
#print axioms ProjectB.CacheReview.unsigned
#print axioms ProjectB.CacheReview.tagged_hash_miss
#print axioms ProjectB.CacheReview.source_hash_miss
#print axioms ProjectB.CacheReview.hash_hit
#print axioms ProjectB.CacheReview.log_exact
#print axioms ProjectB.CacheReview.fresh
#print axioms ProjectB.CacheReview.route_hash
#print axioms ProjectB.CacheReview.route_sign
#print axioms ProjectB.CacheReview.hash_labelled
#print axioms ProjectB.CacheReview.hash_source
#print axioms ProjectB.CacheReview.sign_labelled
#print axioms ProjectB.CacheReview.sign_source
#print axioms ProjectB.CacheReview.final_value
#print axioms ProjectB.CacheReview.verify_labelled
#print axioms ProjectB.CacheReview.verify_source
#print axioms ProjectB.CacheReview.simulate_lookup
#print axioms ProjectB.CacheReview.distinct_reads
