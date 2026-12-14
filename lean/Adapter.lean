import VCVio.CryptoFoundations.SignatureAlg
import VCVio.CryptoFoundations.FiatShamir.QueryBounds

/-! A direct adapter between the pinned VCVio interfaces. This file proves
budget preservation. It does not assert a probability transfer. -/
open OracleSpec OracleComp

namespace ProjectB

variable {M C D R PK SK : Type} [DecidableEq M] [DecidableEq C]

abbrev Spec (M C D R : Type) :=
  (((unifSpec + (M × C →ₒ D)) + (M →ₒ (C × R))) : OracleSpec _)

abbrev Game (M C D R PK SK : Type) :=
  SignatureAlg (OracleComp (unifSpec + (M × C →ₒ D))) M PK SK (C × R)

/-- Route each external query through one ordinary-game query.
The only state available to the adapter is its list of signed addresses. -/
def route : QueryImpl (Spec M C D R)
    (StateT (List (M × C)) (OracleComp (Spec (Bool × M) C D R)))
  | .inl (.inl n) => fun seen =>
      (fun z => (z,seen)) <$> (liftM ((Spec (Bool × M) C D R).query (.inl (.inl n))) :
         OracleComp (Spec (Bool × M) C D R) _)
  | .inl (.inr a) => fun seen =>
      (fun z => (z,seen)) <$> (liftM ((Spec (Bool × M) C D R).query
        (.inl (.inr ((decide (a ∈ seen), a.1),a.2)))) :
          OracleComp (Spec (Bool × M) C D R) _)
  | .inr m => fun seen =>
      (fun z : C × R => (z,(m,z.1) :: seen)) <$>
        (liftM ((Spec (Bool × M) C D R).query (.inr (true,m))) :
          OracleComp (Spec (Bool × M) C D R) _)

def adapt {src : Game M C D R PK SK} (dst : Game (Bool × M) C D R PK SK)
    (A : SignatureAlg.StrongUnforgeableAdversary src) :
    SignatureAlg.UnforgeableAdversary dst where
  main pk := (fun z => ((false, z.1.1), z.1.2)) <$>
    (simulateQ route (A.main pk)).run []

theorem budget {src : Game M C D R PK SK} (dst : Game (Bool × M) C D R PK SK)
    (A : SignatureAlg.StrongUnforgeableAdversary src) (s h : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h) :
    ∀ pk, FiatShamir.signHashQueryBound (Bool × M) ((adapt dst A).main pk) s h := by
  intro pk
  unfold FiatShamir.signHashQueryBound adapt
  simp only [isQueryBoundP_map_iff]
  constructor
  · refine IsQueryBoundP.simulateQ_run_of_step (hQ pk).1 ?_ ?_ []
    all_goals
      rintro ((n | mc) | m) h' seen <;>
        simp [route, StateT.run, isQueryBoundP_query_iff] at h' ⊢
  · refine IsQueryBoundP.simulateQ_run_of_step (hQ pk).2 ?_ ?_ []
    all_goals
      rintro ((n | mc) | m) h' seen <;>
        simp [route, StateT.run, isQueryBoundP_query_iff] at h' ⊢

#print axioms budget
#print axioms SignatureAlg.strongUnforgeableAdvantage_eq_euf_add_sameMessage

end ProjectB
