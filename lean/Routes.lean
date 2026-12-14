import CacheReview

open OracleSpec OracleComp

namespace ProjectB

variable {M C D R : Type} [DecidableEq M] [DecidableEq C]


def routed (x : OracleComp (Spec M C D R) (M × C × R)) (l : List (M × C)) : OracleComp (Spec (Bool × M) C D R) ((Bool × M) × C × R) :=
  (fun z => ((false, z.1.1), z.1.2)) <$> (simulateQ route x).run l

variable (l : List (M × C))

lemma routed_pure (a : M × C × R) :
    routed (D := D) (pure a) l = pure ((false,a.1),a.2) := by
  simp [routed]

lemma routed_unif (n : ℕ) (f : Fin (n+1) → OracleComp (Spec M C D R) (M × C × R)) :
    routed (liftM ((Spec M C D R).query (.inl (.inl n))) >>= f) l =
      (liftM ((Spec (Bool × M) C D R).query (.inl (.inl n))) >>= fun v => routed (f v) l) := by
  have hh : (route (M := M) (C := C) (R := R) (D := D) (.inl (.inl n))).run l =
      (fun z => (z,l)) <$> (liftM ((Spec (Bool × M) C D R).query (.inl (.inl n))) :
         OracleComp (Spec (Bool × M) C D R) _) := rfl
  simp only [routed, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, id_eq, StateT.run_bind, hh, bind_map_left, map_bind]

lemma routed_hash (a : M × C) (f : D → OracleComp (Spec M C D R) (M × C × R)) :
    routed (liftM ((Spec M C D R).query (.inl (.inr a))) >>= f) l =
      (liftM ((Spec (Bool × M) C D R).query (.inl (.inr
        (CacheReview.label (decide (a ∈ l)) a)))) >>= fun v => routed (f v) l) := by
  simp only [routed, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, id_eq, StateT.run_bind,
    CacheReview.route_hash, bind_map_left, map_bind]
  rfl

lemma routed_sign (m : M) (f : C × R → OracleComp (Spec M C D R) (M × C × R)) :
    routed (liftM ((Spec M C D R).query (.inr m)) >>= f) l =
      (liftM ((Spec (Bool × M) C D R).query (.inr (true,m))) >>=
        fun v => routed (f v) ((m,v.1) :: l)) := by
  simp only [routed, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, id_eq, StateT.run_bind,
    CacheReview.route_sign, bind_map_left, map_bind]
  rfl

section ROM
variable {I α β : Type} [DecidableEq I] [SampleableType D]

abbrev Ambient (I D : Type) := OracleComp (unifSpec + (I →ₒ D))

noncomputable def execROM (c : (I →ₒ D).QueryCache) (x : Ambient I D β) : ProbComp β :=
  Prod.fst <$> (simulateQ (I →ₒ D).romImpl x).run c

lemma exec_bind (c : (I →ₒ D).QueryCache) (x : Ambient I D α) (f : α → Ambient I D β) :
    execROM c (x >>= f) = ((simulateQ (I →ₒ D).romImpl x).run c >>=
      fun z => execROM z.2 (f z.1)) := by
  simp only [execROM, simulateQ_bind, StateT.run_bind, map_bind]

lemma exec_map (c : (I →ₒ D).QueryCache) (x : Ambient I D α) (f : α → β) :
    execROM c (f <$> x) = f <$> execROM c x := by
  simp [execROM]

lemma exec_unif (c : (I →ₒ D).QueryCache) (n : ℕ) (f : Fin (n+1) → Ambient I D β) :
    execROM c (liftM ((unifSpec + (I →ₒ D)).query (.inl n)) >>= f) =
     (liftM (unifSpec.query n) >>= fun v => execROM c (f v)) := by
  rw [exec_bind]
  simp [OracleSpec.romImpl, unifFwdImpl]

lemma exec_hash (c : (I →ₒ D).QueryCache) (a : I) (f : D → Ambient I D β) :
    execROM c (liftM ((unifSpec + (I →ₒ D)).query (.inr a)) >>= f) =
     (CacheReview.ro a c >>= fun z => execROM z.2 (f z.1)) := by
  rw [exec_bind]
  simp [OracleSpec.romImpl, CacheReview.ro]
end ROM
end ProjectB
